import order67_lean.lowerprices.Units

/-! Edge floors for a triangle-free diameter-two graph on S. The graph is
presented on all 67 vertices with isolates outside S. In the degree-two case,
the two exclusive sides of its anchors form a complete bipartite graph. -/
namespace Erdos151.Order67.LowerPrices
open Reduction Exterior41
open scoped Classical
noncomputable section

structure Saturated (F : Host) (S I : Set67) : Prop where
  inside : ∀ ⦃x y⦄, F.adj x y → S x
  free : ∀ x y z, ¬ Tri F x y z
  diameter : ∀ ⦃x y⦄, S x → S y → x ≠ y → ¬ F.adj x y → Common F x y
  mate : ∀ x, S x → ∃ y, F.adj x y
  sub : ∀ x, I x → S x
  ind : ∀ ⦃x y⦄, I x → I y → ¬ F.adj x y
  cap : ∀ x, degree F x ≤ count I

namespace Saturated
variable {F : Host} {S I : Set67} (A : Saturated F S I)

private theorem pos {P : Set67} {x : V} (a : P x) : 0 < count P := by
  have h : count (fun y => y = x) ≤ count P := count_mono fun _ e => e.symm ▸ a
  rw [count_singleton] at h
  exact h

include A
private theorem off {x : V} (h : ¬ S x) : degree F x = 0 :=
  count_empty fun _ e => h (A.inside e)

/-- Diameter two covers every other vertex by a neighbour or a two-edge
walk. A return to the root is replaced by the middle vertex itself. -/
theorem reach {x : V} (hx : S x) :
    (count S : Int) - 1 ≤ neighbours F (fun y => (degree F y : Int)) x := by
  let via (y z : V) := F.adj x y ∧ (z = y ∨ z ≠ x ∧ F.adj y z)
  have left (z : V) : keep (S z) 1 - keep (z = x) 1 ≤
      Exterior41.total (fun y => keep (via y z) 1) := by
    rw [indicator]
    by_cases zz : S z ∧ z ≠ x
    · obtain ⟨sz,ne⟩ := zz
      have hit : ∃ y, via y z := by
        by_cases e : F.adj x z
        · exact ⟨z,e,Or.inl rfl⟩
        obtain ⟨y,yx,yz⟩ := A.diameter hx sz (Ne.symm ne) e
        exact ⟨y,F.symm yx,Or.inr ⟨ne,yz⟩⟩
      obtain ⟨y,p⟩ := hit
      have := pos (P := fun y => via y z) p
      simp only [keep,sz,if_true,ne,if_false]
      omega
    by_cases sz : S z
    · have eq : z = x := Classical.byContradiction fun h => zz ⟨sz,h⟩
      simp [keep,eq,hx]
    simp [keep,sz]
    split <;> omega
  have right (y : V) : Exterior41.total (fun z => keep (via y z) 1) =
      keep (F.adj x y) (degree F y : Int) := by
    by_cases e : F.adj x y
    · have ne : x ≠ y := fun h => F.loopless _ (h ▸ e)
      have eq (z : V) : keep (via y z) 1 =
          keep (z = y) 1 + keep (F.adj y z) 1 - keep (z = x) 1 := by
        by_cases b : z = x
        · subst z
          simp [via,keep,e,ne,F.symm e]
        by_cases c : z = y
        · subst z
          simp [via,keep,e,Ne.symm ne,F.loopless]
        simp [via,keep,b,c,e]
      rw [total_congr eq,total_sub,total_add,indicator,indicator,indicator,count_singleton,
        count_singleton,show keep (F.adj x y) (degree F y : Int) = (count (F.adj y) : Int) by simp [keep,e,degree]]
      omega
    simp [via,keep,e]
  have bound := total_le left
  rw [total_sub,indicator,indicator,count_singleton,transpose] at bound
  simp only [right] at bound
  exact bound

theorem reach_max {x : V} (hx : S x) : count S ≤ degree F x * count I + 1 := by
  have bound := Int.le_trans (A.reach hx) (neighbours_le (g := fun _ => (count I : Int))
    (fun y _ => Int.ofNat_le.mpr (A.cap y)))
  rw [neighbours_const,← Int.natCast_mul] at bound
  omega

theorem minimum {x : V} (hx : S x) : linkDelta (count S) (count I) ≤ degree F x := by
  obtain ⟨y,e⟩ := A.mate x hx
  have d : 0 < degree F x := pos e
  have k := Nat.lt_of_lt_of_le d (A.cap x)
  have b := A.reach_max hx
  have u : 0 < degree F x * count I := Nat.mul_pos d k
  have h := (Nat.div_lt_iff_lt_mul k).mpr (show count S - 2 < degree F x * count I by omega)
  unfold linkDelta
  split <;> omega

private theorem count_edges {t : Nat} (low : ∀ x, S x → t ≤ degree F x) :
    ((count S * t : Nat) : Int) ≤ 2 * edges F ∧
    ((count I * t : Nat) : Int) ≤ edges F := by
  have a : (count S : Int) * t ≤ twice F := by
    rw [← total_keep,← sum_degree]
    apply total_le
    intro x
    by_cases s : S x
    · have := low x s
      simp [keep,s,this]
    simp [keep,s]
  have b : (count I : Int) * t ≤ Exterior41.total (fun x => keep (I x) (degree F x : Int)) := by
    rw [← total_keep]
    apply total_le
    intro x
    by_cases s : I x
    · have := low x (A.sub x s)
      simp [keep,s,this]
    simp [keep,s]
  have c : Exterior41.total (fun x => keep (I x) (degree F x : Int)) =
      Exterior41.total (fun y => (into F I y : Int)) := by
    unfold degree into
    simp only [← indicator,take_out]
    rw [transpose]
    refine total_congr fun y => total_congr fun x => ?_
    have eq := propext (show F.adj x y ↔ F.adj y x from ⟨fun e => F.symm e,fun e => F.symm e⟩)
    by_cases h : I x <;> simp [keep,h,eq]
  have d : Exterior41.total (fun x => keep (I x) (degree F x : Int)) +
      Exterior41.total (fun y => (into F I y : Int)) ≤ twice F := by
    rw [← total_add,← sum_degree]
    apply total_le
    intro y
    by_cases h : I y
    · have z : into F I y = 0 := count_empty fun _ e => A.ind h e.1 e.2
      simp [keep,h,z]
    have l : into F I y ≤ degree F y := count_mono (fun _ e => e.2)
    simp [keep,h,l]
  rw [twice_edges] at a d
  rw [c] at b d
  rw [Int.natCast_mul,Int.natCast_mul]
  omega

private theorem moment (low : ∀ x, S x → 3 ≤ degree F x) :
    (count S : Int) * ((count S : Int) - 1 + 3 * count I) ≤
      ((count I : Int) + 3) * (2 * edges F) := by
  let D := fun x => (degree F x : Int)
  let h := (count S : Int)
  let k := (count I : Int)
  have first : h * (h-1) ≤ Exterior41.total (fun x => D x * D x) := by
    change (count S : Int) * _ ≤ Exterior41.total (fun x => (degree F x : Int) * D x)
    rw [← total_keep,← balance]
    apply total_le
    intro x
    by_cases hx : S x
    · simpa [keep,hx] using A.reach hx
    have z : ∀ y, ¬ F.adj x y := fun _ e => hx (A.inside e)
    simp [keep,hx,neighbours,z]
  have second : Exterior41.total (fun x => D x * D x) + h * (3*k) ≤
      (k+3) * twice F := by
    change _ + (count S : Int) * _ ≤ _
    rw [← total_keep,← total_add,← sum_degree,← total_mul]
    apply total_le
    intro x
    change D x * D x + _ ≤ (k+3) * D x
    by_cases hx : S x
    · have d : 3 ≤ D x := Int.ofNat_le.mpr (low x hx)
      have b : D x ≤ k := Int.ofNat_le.mpr (A.cap x)
      have p := Int.mul_nonneg (Int.sub_nonneg_of_le d) (Int.sub_nonneg_of_le b)
      rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm (D x) k] at p
      rw [Int.add_mul,show keep (S x) (3*k) = 3*k by simp [keep,hx]]
      omega
    simp [D,A.off hx,hx,keep]
  rw [twice_edges] at second
  rw [Int.mul_add]
  exact Int.le_trans (Int.add_le_add_right first _) second

private theorem two_neighbours {r : V} (sr : S r) (two : degree F r = 2) :
    ∃ a b, a ≠ b ∧ F.adj r a ∧ F.adj r b ∧ ∀ z, F.adj r z → z = a ∨ z = b := by
  obtain ⟨a,ra⟩ := A.mate r sr
  have other : ∃ b, F.adj r b ∧ a ≠ b := by
    apply Classical.byContradiction
    intro n
    have t : degree F r ≤ count (fun z => z = a) :=
      count_mono fun z e => Classical.byContradiction fun d => n ⟨z,e,Ne.symm d⟩
    rw [count_singleton] at t
    omega
  obtain ⟨b,rb,ab⟩ := other
  let P : Set67 := fun z => z = a ∨ z = b
  have lt : count (fun z => z = a) < count P :=
    count_lt (fun _ h => Or.inl h) (Or.inr rfl : P b) (Ne.symm ab)
  rw [count_singleton] at lt
  refine ⟨a,b,ab,ra,rb,fun z e => ?_⟩
  apply Classical.byContradiction
  intro n
  have t : count P < degree F r :=
    count_lt (by rintro _ (rfl | rfl) <;> assumption) e n
  omega

omit A in
private theorem pair_bound {a b : V}
    (cover : ∀ z, S z → z ≠ a → z ≠ b → F.adj a z ∨ F.adj b z) :
    count S ≤ count (fun x => F.adj a x ∧ ¬ F.adj b x) + degree F b + 2 := by
  let P := fun z => z = a ∨ z = b
  let T := fun z => F.adj a z ∨ F.adj b z
  have t : count S ≤ count T + count P := by
    apply count_cover_le
    intro z h
    by_cases q : P z
    · exact Or.inr q
    exact Or.inl (cover z h (fun e => q (Or.inl e)) (fun e => q (Or.inr e)))
  have p : count P ≤ count (fun z => z = a) + count (fun z => z = b) :=
    count_cover_le fun _ h => h
  rw [count_singleton,count_singleton] at p
  have u : count T ≤ count (fun x => F.adj a x ∧ ¬ F.adj b x) + degree F b := by
    apply count_cover_le
    intro z h
    by_cases c : F.adj b z
    · exact Or.inr c
    exact Or.inl ⟨h.resolve_right c,c⟩
  omega

omit A in
private theorem exclusive_degree {x a b : V} (ax : F.adj a x) (na : ¬ F.adj a b)
    (all : ∀ y, F.adj b y ∧ ¬ F.adj a y → F.adj x y) :
    1 + count (fun y => F.adj b y ∧ ¬ F.adj a y) ≤ degree F x := by
  have z : count (fun y => F.adj b y ∧ ¬ F.adj a y) < degree F x :=
    count_lt all (F.symm ax) (fun p => na (F.symm p.1))
  omega

private theorem bipartite {a b : V} (ab : a ≠ b) (na : ¬ F.adj a b)
    (cover : ∀ z, S z → z ≠ a → z ≠ b → F.adj a z ∨ F.adj b z) :
    (degree F a : Int) + degree F b +
      (count (fun x => F.adj a x ∧ ¬ F.adj b x) : Int) *
      count (fun x => F.adj b x ∧ ¬ F.adj a x) ≤ edges F := by
  let X := fun x => F.adj a x ∧ ¬ F.adj b x
  let Y := fun y => F.adj b y ∧ ¬ F.adj a y
  have nb : ¬ F.adj b a := fun e => na (F.symm e)
  have complete (x y : V) (px : X x) (py : Y y) : F.adj x y := by
    apply Classical.byContradiction
    intro miss
    have ne : x ≠ y := fun eq => py.2 (eq ▸ px.1)
    obtain ⟨z,zx,zy⟩ := A.diameter (A.inside (F.symm px.1)) (A.inside (F.symm py.1)) ne miss
    have za : z ≠ a := fun e => py.2 (e ▸ zy)
    have zb : z ≠ b := fun e => px.2 (e ▸ zx)
    rcases cover z (A.inside zx) za zb with az | bz
    · exact A.free a z x ⟨az,zx,F.symm px.1⟩
    · exact A.free b z y ⟨bz,zy,F.symm py.1⟩
  have lower (v : V) : keep (v = a) (degree F a : Int) +
      keep (v = b) (degree F b : Int) + keep (F.adj a v) 1 + keep (F.adj b v) 1 +
      keep (X v) (count Y : Int) + keep (Y v) (count X : Int) ≤ degree F v := by
    by_cases va : v = a
    · subst v
      simp [keep,X,Y,ab,F.loopless,nb]
    by_cases vb : v = b
    · subst v
      simp [keep,X,Y,Ne.symm ab,F.loopless,na]
    by_cases av : F.adj a v
    · by_cases bv : F.adj b v
      · have t : count (fun z => z = a) + count (fun z => z = b) ≤ degree F v :=
          count_disjoint_le (fun _ h => h.symm ▸ F.symm av) (fun _ h => h.symm ▸ F.symm bv)
            (fun _ h e => ab (h.symm.trans e))
        rw [count_singleton,count_singleton] at t
        simp only [keep,X,Y,av,bv,va,vb,not_true_eq_false,and_false,if_false,if_true]
        omega
      have t := exclusive_degree av na (fun y py => complete v y ⟨av,bv⟩ py)
      change 1 + count Y ≤ degree F v at t
      simp only [keep,va,vb,av,bv,show X v from ⟨av,bv⟩,show ¬ Y v from fun h => bv h.1,
        if_false,if_true]
      omega
    by_cases bv : F.adj b v
    · have t := exclusive_degree bv nb (fun y py => F.symm (complete y v py ⟨bv,av⟩))
      change 1 + count X ≤ degree F v at t
      simp only [keep,va,vb,av,bv,show Y v from ⟨bv,av⟩,show ¬ X v from fun h => av h.1,
        if_false,if_true]
      omega
    simp [keep,va,vb,X,Y,av,bv]
  have t := total_le lower
  simp only [total_add,total_keep,count_singleton,Int.natCast_one,Int.one_mul,Int.mul_one,
    sum_degree,twice_edges] at t
  rw [Int.mul_comm (count Y : Int)] at t
  change (degree F a : Int) + degree F b + degree F a + degree F b +
    (count X : Int) * count Y + (count X : Int) * count Y ≤ 2 * edges F at t
  change _ + (count X : Int) * count Y ≤ _
  omega

private theorem sharpened {r : V} (sr : S r) (two : degree F r = 2)
    (small : count I + 3 ≤ count S) :
    ((2*count S - 5 + (count S - 3 - count I)^2 : Nat) : Int) ≤ edges F := by
  obtain ⟨a,b,ab,ra,rb,row⟩ := A.two_neighbours sr two
  have na : ¬ F.adj a b := fun e => A.free r a b ⟨ra,e,F.symm rb⟩
  have cover (z : V) (sz : S z) (za : z ≠ a) (zb : z ≠ b) : F.adj a z ∨ F.adj b z := by
    by_cases h : r = z
    · exact Or.inl (h ▸ F.symm ra)
    obtain ⟨w,wr,wz⟩ := A.diameter sr sz h (fun e => (row z e).elim za zb)
    rcases row w (F.symm wr) with rfl|rfl
    · exact Or.inl wz
    · exact Or.inr wz
  have pa := pair_bound cover
  have pb := pair_bound (F := F) (a := b) (b := a) (S := S) (fun z sz zb za => (cover z sz za zb).symm)
  have ca := A.cap a
  have cb := A.cap b
  have e := A.bipartite ab na cover
  let X := count (fun x => F.adj a x ∧ ¬ F.adj b x)
  let Y := count (fun z => F.adj b z ∧ ¬ F.adj a z)
  change count S ≤ X + degree F b + 2 at pa
  change count S ≤ Y + degree F a + 2 at pb
  change (degree F a : Int) + degree F b + (X : Int)*Y ≤ edges F at e
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 1 ≤ X by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1 ≤ Y by omega)
  have p := Nat.mul_le_mul (show count S - 3 - count I ≤ i by omega)
    (show count S - 3 - count I ≤ j by omega)
  rw [← Int.natCast_mul,hi,hj] at e
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at e
  rw [Nat.pow_two]
  omega

private theorem moment_nat (low : ∀ x, S x → 3 ≤ degree F x)
    {m : Nat} (e : (m : Int) = edges F) :
    (count S * (count S - 1 + 3 * count I) + 2 * (count I + 3) - 1) /
      (2 * (count I + 3)) ≤ m := by
  have t := A.moment low
  have p : count S * (count S - 1 + 3 * count I) ≤ m * (2 * (count I + 3)) := by
    by_cases s : 1 ≤ count S
    · apply Int.ofNat_le.mp
      simpa only [Int.natCast_mul,Int.natCast_add,Int.natCast_sub s,Int.natCast_one,
        (show ((3:Nat):Int) = 3 by rfl),(show ((2:Nat):Int) = 2 by rfl),e,
        Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] using t
    simp [show count S = 0 by omega]
  apply Nat.lt_succ_iff.mp
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * (count I + 3)),Nat.succ_mul m]
  omega

omit A in
private theorem low_two {h k m : Nat} (sp : k+3 ≤ h) (near : h ≤ 2*k+1)
    (bound : 2*h-5+(h-3-k)^2 ≤ m) :
    h-1+(h-2-k)^2 ≤ m := by
  rw [show h-2-k = (h-3-k)+1 by omega,Nat.pow_two,Nat.add_mul,Nat.mul_add,
    Nat.one_mul,Nat.mul_one]
  rw [Nat.pow_two] at bound
  omega

omit A in
private theorem near_full {h k : Nat} (hk : h ≤ k+2) (positive : h > 0 → 0 < k) :
    h-1+(h-2-k)^2 ≤ k*linkDelta h k := by
  rw [show h-2-k = 0 by omega]
  by_cases e : h ≤ 1
  · simp [show h-1 = 0 by omega]
  have kp := positive (by omega)
  unfold linkDelta
  rw [if_neg (by omega : h ≠ 0),Nat.mul_add,Nat.mul_one]
  by_cases large : h = k+2
  · rw [show h-2=k by omega,Nat.div_self kp,Nat.mul_one]
    omega
  omega

/-- The exact floor in the live price generator, including the moment
improvement. The empty link has count zero. -/
theorem floor : (linkFloor (count S) (count I) : Int) ≤ edges F := by
  let h := count S
  let k := count I
  let m := (edges F).toNat
  have ee : (m : Int) = edges F := by
    unfold m edges
    omega
  have base : max ((h * linkDelta h k + 1) / 2) (k * linkDelta h k) ≤ m := by
    obtain ⟨a,b⟩ := A.count_edges (fun _ sx => A.minimum sx)
    change ((h * linkDelta h k : Nat) : Int) ≤ _ at a
    change ((k * linkDelta h k : Nat) : Int) ≤ _ at b
    omega
  rw [← ee]
  apply Int.ofNat_le.mpr
  change linkFloor h k ≤ m
  unfold linkFloor basicFloor
  dsimp only
  by_cases sp : k+3 ≤ h
  · rw [if_pos sp]
    by_cases low : ∀ x, S x → 3 ≤ degree F x
    · obtain ⟨a,b⟩ := A.count_edges low
      have c := A.moment_nat low ee
      change ((h * 3 : Nat) : Int) ≤ _ at a
      change ((k * 3 : Nat) : Int) ≤ _ at b
      change (h * (h - 1 + 3 * k) + 2 * (k + 3) - 1) / (2 * (k + 3)) ≤ m at c
      omega
    obtain ⟨r,n⟩ := Classical.not_forall.mp low
    obtain ⟨sr,small⟩ := Classical.not_imp.mp n
    have bg := A.reach_max sr
    change h ≤ degree F r * k + 1 at bg
    have t : degree F r = 2 := by
      by_cases c : degree F r ≤ 1
      · have m1 := Nat.mul_le_mul_right k c
        rw [Nat.one_mul] at m1
        omega
      omega
    rw [t] at bg
    have sh := A.sharpened sr t sp
    have d : 2*h - 5 + (h-3-k)^2 ≤ m := by
      rw [← ee] at sh
      exact Int.ofNat_le.mp sh
    have z := low_two sp bg d
    omega
  · rw [if_neg sp]
    have posk : h > 0 → 0 < k := by
      intro p
      have exists_x : ∃ x, S x := by
        apply Classical.byContradiction
        intro n
        have q : h = 0 := count_empty fun x sx => n ⟨x,sx⟩
        omega
      obtain ⟨x,hx⟩ := exists_x
      obtain ⟨y,e⟩ := A.mate x hx
      exact Nat.lt_of_lt_of_le (pos e) (A.cap x)
    have z := near_full (show h ≤ k+2 by omega) posk
    omega

end Saturated
end
end Erdos151.Order67.LowerPrices
