import order67_lean.exterior41.Exterior41

/-! The two small induced regions needed for the exterior weight floors.
Bare labels in this file are always tested in G, even after a deletion. -/

namespace Erdos151.Order67.Weighted27
open Reduction Exterior41
open scoped Classical

/-- Ambient bare graph restricted to Z, keeping isolates. -/
def barePart (G : Host) (Z : Set67) : Host where
  adj x y := Z x ∧ Z y ∧ Bare G x y
  symm := fun ⟨hx,hy,e,ne⟩ => ⟨hy,hx,G.symm e,fun ⟨i,a,b⟩ => ne ⟨i,b,a⟩⟩
  loopless := fun i e => G.loopless i e.2.2.1

def SafeCap (G : Host) (Z : Set67) (k : Nat) : Prop :=
  ∀ A : Set67, (∀ i, A i → Z i) → Safe G A → count A ≤ k

def BareFree (G : Host) (Z : Set67) : Prop :=
  ∀ x y, Z x → Z y → ¬ Bare G x y

/-- Two finite inputs. The first needs only minimum degree on the naked
18-set from Caps.md (Additional rigidity), even for two disjoint bare pairs.
The second is the order-15 exclusion in TwoBare.md. -/
structure RegionCaps (G : Host) : Prop where
  rigidity18 : K4Free G → ∀ D, count D = 18 → BareFree G D → SafeCap G D 8 →
    ∀ i, D i → 7 ≤ into G D i
  twoBare15 : K4Free G → ∀ D, count D = 15 → edges (barePart G D) ≤ 2 →
    SafeCap G D 7 → False

variable {G : Host} {S T Z D : Set67} {x y z w i : V}

theorem barePart_twice (G : Host) (Z : Set67) :
    barePairs G Z = 2 * edges (barePart G Z) := by
  unfold barePairs markedPairs
  rw [← twice_edges,← sum_degree,← sum_degree,← sum_degree,← total_sub]
  apply total_congr
  intro x
  have add : degree (inherited G Z) x + degree (barePart G Z) x = degree (cut G Z) x := by
    apply Nat.le_antisymm
    · exact count_disjoint_le (fun _ e => ⟨e.1.1,e.2⟩) (fun _ e => ⟨e.2.2.1,e.1,e.2.1⟩)
        (fun _ e b => b.2.2.2 e.1.2)
    · apply count_cover_le
      intro y e
      by_cases m : Common G x y
      · exact .inl ⟨⟨e.1,m⟩,e.2⟩
      · exact .inr ⟨e.2.1,e.2.2,e.1,m⟩
  omega

theorem atMostTwo (bare : barePairs G S ≤ 4) (sub : ∀ i, Z i → S i) :
    edges (barePart G Z) ≤ 2 := by
  have le : Sub (barePart G Z) (barePart G S) :=
    fun _ _ e => ⟨sub _ e.1,sub _ e.2.1,e.2.2⟩
  have := twice_mono le
  rw [twice_edges,twice_edges] at this
  rw [barePart_twice] at bare
  omega

namespace Region

def erase (Z : Set67) (x : V) : Set67 := fun i => Z i ∧ i ≠ x

theorem erase_size (hx : Z x) : count (erase Z x) + 1 = count Z := by
  have lo := count_lt (S := erase Z x) (fun _ h => h.1) hx (fun h => h.2 rfl)
  have hi := count_cover_le (U := Z) (S := erase Z x) (T := fun i => i = x)
    (fun i h => (Classical.em (i = x)).symm.imp_left fun e => ⟨h,e⟩)
  rw [count_singleton] at hi
  omega

theorem erase_less (hx : Z x) (hy : Z y) (b : Bare G x y) :
    edges (barePart G (erase Z x)) < edges (barePart G Z) := by
  have lt : pairs (barePart G (erase Z x)).adj < pairs (barePart G Z).adj :=
    pairs_lt (fun _ _ e => ⟨e.1.1,e.2.1.1,e.2.2⟩) (x := x) (y := y)
      ⟨hx,hy,b⟩ (fun e => e.1.2 rfl)
  have h := Int.ofNat_lt.mpr lt
  change twice _ < twice _ at h
  rw [twice_edges,twice_edges] at h
  omega

theorem free_zero (zero : edges (barePart G Z) ≤ 0) : BareFree G Z := by
  intro x y hx hy b
  have lt := erase_less hx hy b
  unfold edges at lt zero
  omega

theorem inheritedCap {k : Nat} (cap : SafeCap G Z k) (sub : ∀ i, D i → Z i) :
    SafeCap G D k := fun A inc => cap A (fun i h => sub i (inc i h))

theorem positionCap {k : Nat} (h4 : K4Free G) (cap : SafeCap G Z k) (v : V) :
    into G Z v ≤ k := by
  have safe := safe_neighbourhood h4 v
  apply cap _ (fun _ h => h.1)
  exact ⟨fun _ a _ b _ c => safe.1 _ a.2 _ b.2 _ c.2,fun _ a _ b => safe.2 _ a.2 _ b.2⟩

theorem into_erase (hx : Z x) (vx : G.adj i x) :
    into G (erase Z x) i < into G Z i :=
  count_lt (fun _ h => ⟨h.1.1,h.2⟩) (v := x) ⟨hx,vx⟩ (fun h => h.1.2 rfl)

theorem hit_of_positive (p : 0 < into G Z i) : ∃ x, Z x ∧ G.adj i x := by
  apply Classical.byContradiction
  intro no
  have z : into G Z i = 0 := count_empty (fun x h => no ⟨x,h⟩)
  omega

section Eight

variable (caps : RegionCaps G) (h4 : K4Free G) (cap : SafeCap G Z 8) (n : count Z = 20)
  (few : edges (barePart G Z) ≤ 2)
include caps h4 cap n

theorem projection (hx : Z x) (hz : Z z) (zx : z ≠ x)
    (free : BareFree G (erase (erase Z x) z)) (hi : Z i) (ix : i ≠ x) (iz : i ≠ z) :
    7 ≤ into G (erase (erase Z x) z) i := by
  have := erase_size (Z := erase Z x) (x := z) ⟨hz,zx⟩
  have := erase_size hx
  exact caps.rigidity18 h4 _ (by omega) free (inheritedCap cap fun _ h => h.1.1)
    i ⟨⟨hi,ix⟩,iz⟩

/-- Two neighbours of a position in Z cannot cover all its bare edges.
Deletion would lower that position's degree from at most eight to at most six. -/
theorem noCover (hx : Z x) (hz : Z z) (zx : z ≠ x)
    (free : BareFree G (erase (erase Z x) z)) (hi : Z i)
    (ix : G.adj i x) (iz : G.adj i z) : False := by
  have := projection caps h4 cap n hx hz zx free hi
    (fun e => G.loopless x (e ▸ ix)) (fun e => G.loopless z (e ▸ iz))
  have := into_erase hx ix
  have := into_erase (Z := erase Z x) (x := z) ⟨hz,zx⟩ iz
  have := positionCap h4 cap i
  omega

theorem noOneCover (hx : Z x) (hi : Z i) (ix : G.adj i x)
    (free : BareFree G (erase Z x)) : False := by
  have ix' : i ≠ x := fun e => G.loopless x (e ▸ ix)
  have fresh : ∃ z, erase (erase Z x) i z := by
    apply Classical.byContradiction
    intro no
    have := count_empty (S := erase (erase Z x) i) (fun z hz => no ⟨z,hz⟩)
    have := erase_size (Z := erase Z x) (x := i) ⟨hi,ix'⟩
    have := erase_size hx
    omega
  obtain ⟨z,⟨hz,zx⟩,zi⟩ := fresh
  have p := projection caps h4 cap n hx hz zx
    (fun _ _ h k => free _ _ h.1 k.1) hi ix' (Ne.symm zi)
  obtain ⟨w,⟨⟨hw,wx⟩,_⟩,iw⟩ := hit_of_positive (Nat.lt_of_lt_of_le (by decide : 0 < 7) p)
  exact noCover caps h4 cap n hx hw wx (fun _ _ h k => free _ _ h.1 k.1) hi ix iw

theorem someBare : ∃ x y, Z x ∧ Z y ∧ Bare G x y := by
  apply Classical.byContradiction
  intro no
  have free : BareFree G Z := fun x y hx hy b => no ⟨x,y,hx,hy,b⟩
  obtain ⟨D,sub,nd⟩ := select (P := Z) (k := 18) (by omega)
  have nonempty : ∃ i, D i := by
    apply Classical.byContradiction
    intro empty
    have := count_empty (S := D) (fun i hi => empty ⟨i,hi⟩)
    omega
  obtain ⟨i,hi⟩ := nonempty
  have p := caps.rigidity18 h4 D nd (fun _ _ a b => free _ _ (sub _ a) (sub _ b))
    (inheritedCap cap sub) i hi
  obtain ⟨x,hx,ix⟩ := hit_of_positive (Nat.lt_of_lt_of_le (by decide : 0 < 7) p)
  exact noOneCover caps h4 cap n (sub x hx) (sub i hi) ix
    (fun _ _ a b => free _ _ a.1 b.1)

include few

omit caps h4 cap n in
theorem freeTwo (hx : Z x) (hy : Z y) (xy : Bare G x y)
    (hz : Z z) (hw : Z w) (zw : Bare G z w) (zx : z ≠ x) (wx : w ≠ x) :
    BareFree G (erase (erase Z x) z) := by
  have := erase_less hx hy xy
  have := erase_less (Z := erase Z x) ⟨hz,zx⟩ ⟨hw,wx⟩ zw
  apply free_zero
  omega

theorem twenty : False := by
  obtain ⟨x,y,hx,hy,xy⟩ := someBare caps h4 cap n
  have second : ∃ z w, erase Z x z ∧ erase Z x w ∧ Bare G z w := by
    apply Classical.byContradiction
    intro no
    exact noOneCover caps h4 cap n hx hy (G.symm xy.1)
      (fun z w hz hw b => no ⟨z,w,hz,hw,b⟩)
  obtain ⟨z,w,⟨hz,zx⟩,⟨hw,wx⟩,zw⟩ := second
  have wz : w ≠ z := fun e => G.loopless z (e ▸ zw.1)
  have yx : y ≠ x := fun e => G.loopless x (e ▸ xy.1)
  have yxb : Bare G y x := ⟨G.symm xy.1,fun ⟨i,a,b⟩ => xy.2 ⟨i,b,a⟩⟩
  have wzb : Bare G w z := ⟨G.symm zw.1,fun ⟨i,a,b⟩ => zw.2 ⟨i,b,a⟩⟩
  have fxz := freeTwo few hx hy xy hz hw zw zx wx
  have fxw := freeTwo few hx hy xy hw hz wzb wx zx
  have wy : w ≠ y := by
    intro e
    subst w
    exact noCover caps h4 cap n hx hz zx fxz hy (G.symm xy.1) (G.symm zw.1)
  have zy : z ≠ y := by
    intro e
    subst z
    exact noCover caps h4 cap n hx hw wx fxw hy (G.symm xy.1) zw.1
  have fyz := freeTwo few hy hx yxb hz hw zw zy wy
  have seven (u v j) (hu : Z u) (hv : Z v) (vu : v ≠ u)
      (f : BareFree G (erase (erase Z u) v)) (hj : Z j) (ju : j ≠ u) (jv : j ≠ v) :
      7 ≤ into G Z j :=
    Nat.le_trans (projection caps h4 cap n hu hv vu f hj ju jv)
      (count_mono fun _ t => ⟨t.1.1.1,t.2⟩)
  have dx := seven y z x hy hz zy fyz hx (Ne.symm yx) (Ne.symm zx)
  have dy := seven x z y hx hz zx fxz hy yx (Ne.symm zy)
  have dz := seven x w z hx hw wx fxw hz zx (Ne.symm wz)
  let N := fun v i => Z i ∧ G.adj v i
  let U := fun i => N x i ∨ N y i
  have a := count_disjoint_le (S := N x) (T := N y) (U := U) (fun _ h => .inl h)
    (fun _ h => .inr h) (fun i h k => xy.2 ⟨i,G.symm h.2,G.symm k.2⟩)
  have b := count_disjoint_le (S := U) (T := N z) (U := Z)
    (fun _ h => h.elim (fun e => e.1) (fun e => e.1)) (fun _ h => h.1) (by
      rintro i (h|h) k
      · exact noCover caps h4 cap n hx hz zx fxz k.1 (G.symm h.2) (G.symm k.2)
      · exact noCover caps h4 cap n hy hz zy fyz k.1 (G.symm h.2) (G.symm k.2))
  change 7 ≤ count (N x) at dx
  change 7 ≤ count (N y) at dy
  change 7 ≤ count (N z) at dz
  omega
end Eight

end Region

/-- Inherited labels suffice for every subset of the 27-set. -/
theorem missedEight (caps : RegionCaps G) (h4 : K4Free G) (bare : barePairs G S ≤ 4)
    (sub : ∀ i, Z i → S i) (cap : SafeCap G Z 8) : count Z ≤ 19 := by
  apply Nat.le_of_not_gt
  intro big
  obtain ⟨D,inc,size⟩ := select (P := Z) (k := 20) big
  exact Region.twenty caps h4 (Region.inheritedCap cap inc) size
    (atMostTwo bare fun i h => sub i (inc i h))

theorem missedSeven (caps : RegionCaps G) (h4 : K4Free G) (bare : barePairs G S ≤ 4)
    (sub : ∀ i, Z i → S i) (cap : SafeCap G Z 7) : count Z ≤ 14 := by
  apply Nat.le_of_not_gt
  intro big
  obtain ⟨D,inc,size⟩ := select (P := Z) (k := 15) big
  exact caps.twoBare15 h4 D size (atMostTwo bare fun i h => sub i (inc i h))
    (Region.inheritedCap cap inc)

def missed (G : Host) (S T : Set67) : Set67 :=
  fun i => S i ∧ ∀ j, T j → ¬ G.adj i j

theorem missedCap (c : Cap G) (sub : ∀ j, T j → ¬ S j) (safe : Safe G T) :
    SafeCap G (missed G S T) (13 - count T) := by
  intro A inc ok
  have dis (i) (hi : A i) (j) (hj : T j) := (inc i hi).2 j hj
  have add := count_disjoint_le (S := A) (T := T) (U := fun i => A i ∨ T i)
    (fun _ h => .inl h) (fun _ h => .inr h) (fun i a t => sub i t (inc i a).1)
  apply Nat.le_sub_of_add_le
  apply Nat.le_trans add
  apply c
  constructor
  · rintro i (hi|hi) j (hj|hj) k (hk|hk) t
    · exact ok.1 _ hi _ hj _ hk t
    · exact dis j hj k hk t.2.1
    · exact dis i hi j hj t.1
    · exact dis i hi j hj t.1
    · exact dis k hk i hi t.2.2
    · exact dis j hj k hk t.2.1
    · exact dis k hk i hi t.2.2
    · exact safe.1 _ hi _ hj _ hk t
  · rintro i (hi|hi) j (hj|hj) b
    · exact ok.2 _ hi _ hj b
    · exact dis i hi j hj b.1
    · exact dis j hj i hi (G.symm b.1)
    · exact safe.2 _ hi _ hj b

/-- Distinct hits are bounded by the mass, counting every ambient contact. -/
theorem missedMass (G : Host) (S T : Set67) :
    (count S : Int) ≤ (count (missed G S T) : Int) + mass G T S := by
  rw [mass_symm]
  unfold mass
  rw [← indicator,← indicator,← total_add]
  apply total_le
  intro i
  by_cases si : S i
  · by_cases m : missed G S T i
    · simp [keep,si,m]
      omega
    · have pos : 0 < into G T i := by
        by_cases meet : ∃ j, T j ∧ G.adj i j
        · obtain ⟨j,hj⟩ := meet
          have one : count (fun x => x = j) ≤ into G T i :=
            count_mono (fun _ e => e.symm ▸ hj)
          rw [count_singleton] at one
          exact one
        · exact (m ⟨si,fun j tj e => meet ⟨j,tj,e⟩⟩).elim
      simp only [keep,si,m,if_false,if_true]
      omega
  · have m : ¬ missed G S T i := fun h => si h.1
    simp [keep,si,m]

theorem floors (caps : RegionCaps G) (h : Local27 G S) (bare : barePairs G S ≤ 4)
    (sub : ∀ x, T x → ¬ S x) (safe : Safe G T) :
    (count T = 5 → 8 ≤ mass G T S) ∧ (count T = 6 → 13 ≤ mass G T S) := by
  have cap := missedCap h.cap sub safe
  have bound := missedMass G S T
  rw [h.size] at bound
  constructor
  · intro e
    rw [e] at cap
    have := missedEight caps h.four bare (fun _ a => a.1) cap
    omega
  · intro e
    rw [e] at cap
    have := missedSeven caps h.four bare (fun _ a => a.1) cap
    omega

end Erdos151.Order67.Weighted27
