import order67_lean.lowerprices.Crossing
import order67_lean.lowerprices.Interface

/-! An eight-edge cut for individual minimal witnesses. Number each cut
edge by its endpoint on the chosen side, followed by its other endpoint.
Two such edges conflict when they belong to one triangle. -/
namespace Erdos151.Order67.LowerPrices
open Reduction Exterior41
open scoped Classical

variable {G Q : Host}

private def conflicts (Q : Host) : Graph (V × V) where
  adj a b := (a.1 = b.1 ∧ Q.adj a.2 b.2) ∨ (a.2 = b.2 ∧ Q.adj a.1 b.1)
  symm := fun e => e.imp (fun h => ⟨h.1.symm,Q.symm h.2⟩) (fun h => ⟨h.1.symm,Q.symm h.2⟩)
  loopless := fun _ e => e.elim (fun h => Q.loopless _ h.2) (fun h => Q.loopless _ h.2)

private theorem conflict_free (k : K4Free Q) (a b c : V × V)
    (ha : Q.adj a.1 a.2) (hb : Q.adj b.1 b.2) (hc : Q.adj c.1 c.2) :
    ¬ Tri (conflicts Q) a b c := by
  obtain ⟨x,y⟩ := a
  obtain ⟨u,v⟩ := b
  obtain ⟨r,s⟩ := c
  intro t
  simp only [conflicts,Tri] at t ha hb hc
  rcases t with ⟨⟨rfl,e⟩ | ⟨rfl,e⟩,⟨rfl,f⟩ | ⟨rfl,f⟩,⟨g,h⟩ | ⟨g,h⟩⟩
  · exact k x y v s ha hb hc ⟨e,f,h⟩
  · exact Q.loopless _ h
  · exact Q.loopless _ (g ▸ f)
  · exact Q.loopless _ (g ▸ e)
  · exact Q.loopless _ (g ▸ e)
  · exact Q.loopless _ (g ▸ f)
  · exact Q.loopless _ h
  · exact k y x u r (Q.symm ha) (Q.symm hb) (Q.symm hc) ⟨e,f,h⟩

private noncomputable def crossList (Q : Host) (S : Set67) : List (V × V) :=
  collect fun x => collect fun y => if S x ∧ ¬ S y ∧ Q.adj x y then [(x,y)] else []

private theorem cross_mem {S : Set67} {a : V × V} :
    a ∈ crossList Q S ↔ S a.1 ∧ ¬ S a.2 ∧ Q.adj a.1 a.2 := by
  obtain ⟨x,y⟩ := a
  unfold crossList collect
  constructor
  · intro h
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
    split at h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      assumption
    · contradiction
  · intro h
    refine List.mem_flatMap.mpr ⟨x,List.mem_finRange _,List.mem_flatMap.mpr
      ⟨y,List.mem_finRange _,?_⟩⟩
    rw [if_pos h]
    exact List.mem_cons_self ..

private theorem cross_size (Q : Host) (S : Set67) :
    ((crossList Q S).length : Int) = mass Q S (complement S) := by
  unfold crossList mass into
  simp only [collect_length,← indicator,take_out]
  refine total_congr fun x => total_congr fun y => ?_
  by_cases a : S x <;> by_cases b : S y <;> by_cases e : Q.adj x y <;>
    simp [keep,complement,a,b,e]

private theorem orient_conflicts {α : Type} {C : Graph α} (f : α → α → Bool)
    (sym : ∀ a b, f a b = f b a) (split : WitnessCore.Split C (fun _ => True)) :
    ∃ b : α → Bool, ∀ x y, C.adj x y → ¬ (b x = f x y ∧ f x y = b y) := by
  obtain ⟨b,one⟩ := split
  by_cases bad : ∃ i j, C.adj i j ∧ b i = f i j ∧ f i j = b j
  · obtain ⟨i,j,ij,p,q⟩ := bad
    refine ⟨fun a => !(b a),?_⟩
    rintro x y xy ⟨u,v⟩
    have h : b x = b y := by simpa using u.trans v
    rcases one trivial trivial xy h trivial trivial ij (p.trans q) with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have ne := u.trans p.symm
      cases e : b x <;> simp [e] at ne
    · have ne := u.trans ((sym x y).trans q)
      cases e : b x <;> simp [e] at ne
  · exact ⟨b,fun x y e h => bad ⟨x,y,e,h⟩⟩

private theorem paint_cut (k : K4Free Q) (S : Set67)
    (small : mass Q S (complement S) < 8)
    (f : (V × V) → (V × V) → Bool) (sym : ∀ a b, f a b = f b a) :
    ∃ b : V × V → Bool, ∀ a c, a ∈ crossList Q S → c ∈ crossList Q S →
      (conflicts Q).adj a c → ¬ (b a = f a c ∧ f a c = b c) := by
  let L := crossList Q S
  let C := pull (conflicts Q) L.get
  have adj (i : Fin L.length) : Q.adj (L.get i).1 (L.get i).2 :=
    (cross_mem.mp (List.get_mem L i)).2.2
  have tf : WitnessCore.TriangleFreeOn C (fun _ => True) := fun i j r _ _ _ =>
    conflict_free k _ _ _ (adj i) (adj j) (adj r)
  have seven : count (fun _ : Fin L.length => True) ≤ 7 := by
    rw [count_all]
    rw [← cross_size] at small
    unfold L
    omega
  obtain ⟨col,ok⟩ := orient_conflicts (fun i j => f (L.get i) (L.get j))
    (fun _ _ => sym _ _) (WitnessCore.split_of_le_seven tf seven)
  have pick : ∀ a ∈ L, ∃ i, L.get i = a := fun _ h => List.mem_iff_get.mp h
  let idx (a) (h : a ∈ L) := Classical.choose (pick a h)
  have eq (a) (h : a ∈ L) : L.get (idx a h) = a := Classical.choose_spec (pick a h)
  refine ⟨fun a => if h : a ∈ L then col (idx a h) else false,?_⟩
  intro a c ha hc
  change a ∈ L at ha
  change c ∈ L at hc
  simp only [dif_pos ha,dif_pos hc]
  have step := ok (idx a ha) (idx c hc)
  change (conflicts Q).adj (L.get (idx a ha)) (L.get (idx c hc)) → _ at step
  rw [eq a ha,eq c hc] at step
  exact step

/-- Choose good colourings on the two sides. Any mixed triangle has
two cut edges. A split of the conflict graph leaves at most one pair of
these with equal colours, and the orientation is chosen against that
pair's third edge. -/
theorem cut_eight (k : K4Free Q) (m : Minimal Q) (S : Set67)
    (left : ∃ v, support Q v ∧ S v) (right : ∃ v, support Q v ∧ ¬ S v) :
    8 ≤ mass Q S (complement S) := by
  apply Int.le_of_not_gt
  intro small
  obtain ⟨i,⟨j,e⟩,si⟩ := left
  obtain ⟨u,⟨v,t⟩,nu⟩ := right
  obtain ⟨c,gc⟩ := m.2 (cut Q S) (cut_sub _ _) (fun h => nu (h t).2.1)
  obtain ⟨d,gd⟩ := m.2 (cut Q (complement S)) (cut_sub _ _) (fun h => (h e).2.1 si)
  let f (a b : V × V) := if a.1 = b.1 then d a.2 b.2 else c a.1 b.1
  have sym : ∀ a b, f a b = f b a := by
    intro a b
    by_cases eq : a.1 = b.1
    · simp [f,eq,gd.1 a.2 b.2]
    · simp [f,eq,Ne.symm eq,gc.1 a.1 b.1]
  obtain ⟨b,ok⟩ := paint_cut k S small f sym
  let p (x y : V) :=
    if S x then (if S y then c x y else b (x,y))
    else (if S y then b (y,x) else d x y)
  have leftOnly (x y z : V) (sx : S x) (ny : ¬ S y) (nz : ¬ S z)
      (xy : Q.adj x y) (yz : Q.adj y z) (zx : Q.adj z x) :
      ¬ (p x y = p y z ∧ p y z = p z x) := by
    have step := ok (x,y) (x,z) (cross_mem.mpr ⟨sx,ny,xy⟩)
      (cross_mem.mpr ⟨sx,nz,Q.symm zx⟩) (.inl ⟨rfl,yz⟩)
    simpa [p,f,sx,ny,nz] using step
  have rightOnly (x y z : V) (nx : ¬ S x) (sy : S y) (sz : S z)
      (xy : Q.adj x y) (yz : Q.adj y z) (zx : Q.adj z x) :
      ¬ (p x y = p y z ∧ p y z = p z x) := by
    have ne : y ≠ z := fun h => Q.loopless _ (h ▸ yz)
    have step := ok (y,x) (z,x) (cross_mem.mpr ⟨sy,nx,Q.symm xy⟩)
      (cross_mem.mpr ⟨sz,nx,zx⟩) (.inr ⟨rfl,yz⟩)
    simpa [p,f,nx,sy,sz,ne] using step
  apply m.1
  refine ⟨p,?_,?_⟩
  · intro x y
    by_cases sx : S x <;> by_cases sy : S y <;> simp [p,sx,sy,gc.1 x y,gd.1 x y]
  rintro x y z xy yz zx ⟨a,h⟩
  have r := (a.trans h).symm
  by_cases sx : S x <;> by_cases sy : S y <;> by_cases sz : S z
  · apply gc.2 x y z ⟨xy,sx,sy⟩ ⟨yz,sy,sz⟩ ⟨zx,sz,sx⟩
    exact ⟨by simpa [p,sx,sy,sz] using a,by simpa [p,sx,sy,sz] using h⟩
  · exact rightOnly z x y sz sx sy zx xy yz ⟨r,a⟩
  · exact rightOnly y z x sy sz sx yz zx xy ⟨h,r⟩
  · exact leftOnly x y z sx sy sz xy yz zx ⟨a,h⟩
  · exact rightOnly x y z sx sy sz xy yz zx ⟨a,h⟩
  · exact leftOnly y z x sy sz sx yz zx xy ⟨h,r⟩
  · exact leftOnly z x y sz sx sy zx xy yz ⟨r,a⟩
  · apply gd.2 x y z ⟨xy,sx,sy⟩ ⟨yz,sy,sz⟩ ⟨zx,sz,sx⟩
    exact ⟨by simpa [p,sx,sy,sz] using a,by simpa [p,sx,sy,sz] using h⟩

open Lower33

/-- Total old excess at the vertices outside S, excluding isolates. -/
noncomputable def lost (Q : Host) (S : Set67) :=
  Exterior41.total fun v => keep (¬ S v) (weight Q v)

theorem lost_nonneg (eight : MinEight Q) (S : Set67) : 0 ≤ lost Q S := by
  rw [← total_zero]
  apply Exterior41.total_le
  intro v
  by_cases h : support Q v
  · have := eight v h
    by_cases s : S v <;> simp [keep,weight,h,s] <;> omega
  · simp [keep,weight,h,isolated h]

/-- The nonempty successor in the deletion recurrence is a further
restriction of the old induced marked graph. No surviving vertex may
lose its last marked edge. -/
theorem exact_drop (Q : Host) (S : Set67)
    (stay : ∀ x, S x → support Q x → support (cut Q S) x) :
    exc Q = exc (cut Q S) + mass Q S (complement S) + lost Q S := by
  unfold exc mass lost
  rw [← sum_weight,← sum_weight,← total_add,← total_add]
  apply total_congr
  intro x
  by_cases s : S x
  · have eq : support (cut Q S) x = support Q x :=
      propext ⟨fun ⟨v,e⟩ => ⟨v,e.1⟩,stay x s⟩
    have := partition_degree Q S x
    simp only [weight,eq,keep,s,if_true,not_true,if_false,inside_degree s]
    omega
  · have iso : ¬ support (cut Q S) x := fun ⟨_,e⟩ => s e.2.1
    simp [keep,s,weight,iso,isolated iso]

/-- A witness through an omitted vertex must intersect the surviving
set whenever the omitted side is smaller than the witness order floor. -/
theorem live_cut {q : Nat} {P : Set67} (k : K4Free G)
    (floor : WitnessCore.OrderFloor G q) (S : Set67)
    (sub : ∀ x, S x → WitnessCore.live G P x)
    (proper : count S < count (WitnessCore.live G P))
    (small : count (WitnessCore.live G P) < count S + q) :
    8 ≤ mass (inherited G (WitnessCore.live G P)) S (complement S) := by
  have missing : ∃ v, WitnessCore.live G P v ∧ ¬ S v := by
    apply Classical.byContradiction
    intro no
    exact Nat.not_lt_of_ge (count_mono fun x h =>
      Classical.byContradiction fun hs => no ⟨x,h,hs⟩) proper
  obtain ⟨v,⟨R,w,r,h⟩,out⟩ := missing
  have inc := WitnessCore.supported_live w r
  have meet : ∃ x, support R x ∧ S x := by
    apply Classical.byContradiction
    intro no
    have n := count_disjoint_le sub inc (fun x sx rx => no ⟨x,rx,sx⟩)
    have : q ≤ count (WitnessCore.support R) := floor R w
    omega
  have edge : Sub R (inherited G (WitnessCore.live G P)) :=
    WitnessCore.sub_inherited_iff.mpr ⟨w.1,inc⟩
  refine Int.le_trans (cut_eight (k.mono (w.1.trans (marked_sub G))) w.2 S meet ⟨v,h,out⟩) ?_
  apply Exterior41.total_le
  intro x
  by_cases sx : S x
  · simp only [keep,if_pos sx]
    exact Int.ofNat_le.mpr (count_mono fun _ e => ⟨e.1,edge e.2⟩)
  · simp [keep,sx]

/-- The successor uses the ambient labels on its own live union.
It need not satisfy an order theorem about the ambient host itself. -/
theorem live_drop {q : Nat} {P P' : Set67} (k : K4Free G)
    (floor : WitnessCore.OrderFloor G q) (sub : ∀ x, P' x → P x)
    (proper : count (WitnessCore.live G P') < count (WitnessCore.live G P))
    (small : count (WitnessCore.live G P) < count (WitnessCore.live G P') + q) :
    exc (inherited G (WitnessCore.live G P')) + 8 +
      lost (inherited G (WitnessCore.live G P)) (WitnessCore.live G P') ≤
      exc (inherited G (WitnessCore.live G P)) := by
  let U := WitnessCore.live G P
  let S := WitnessCore.live G P'
  have inc : ∀ v, S v → U v := fun _ h => WitnessCore.live_mono sub h
  have edge := live_cut k floor S inc proper small
  have eq : cut (inherited G U) S = inherited G S :=
    Graph.ext (fun _ _ e => ⟨e.1.1,e.2⟩)
      (fun x y e => ⟨⟨e.1,inc x e.2.1,inc y e.2.2⟩,e.2⟩)
  have stay : ∀ x, S x → support (inherited G U) x → support (cut (inherited G U) S) x := by
    rw [eq]
    intro x h _
    exact WitnessCore.support_iff_degree_pos.mpr
      (Nat.lt_of_lt_of_le (by decide : 0 < 8) (WitnessCore.live_degree k h))
  have drop := exact_drop (inherited G U) S stay
  rw [eq] at drop
  change exc (inherited G S) + 8 + lost (inherited G U) S ≤ exc (inherited G U)
  rw [drop]
  exact Int.add_le_add_right (Int.add_le_add_left edge _) _

/-- An individual witness may omit induced edges. Only the inequality
is asserted against its own excess. -/
theorem live_gain {q : Nat} {P : Set67} (k : K4Free G) (w : Witness G Q)
    (s : WitnessCore.Supported Q P) (floor : WitnessCore.OrderFloor G q)
    (proper : order Q < count (WitnessCore.live G P))
    (small : count (WitnessCore.live G P) < order Q + q) :
    exc Q + 8 ≤ exc (inherited G (WitnessCore.live G P)) := by
  let R := inherited G (WitnessCore.live G P)
  have sup := WitnessCore.supported_live w s
  have bound : 8 ≤ mass R (support Q) (complement (support Q)) :=
    live_cut k floor (support Q) sup proper small
  have inc : Sub Q R := WitnessCore.sub_inherited_iff.mpr ⟨w.1,sup⟩
  have sub : Sub Q (cut R (support Q)) :=
    fun x y e => ⟨inc e,⟨y,e⟩,⟨x,Q.symm e⟩⟩
  have eq : support (cut R (support Q)) = support Q := by
    funext x
    exact propext ⟨fun ⟨_,e⟩ => e.2.1,fun ⟨y,e⟩ => ⟨y,sub e⟩⟩
  have gain : exc Q ≤ exc (cut R (support Q)) := by
    unfold exc order
    rw [eq]
    exact Int.sub_le_sub_right (twice_mono sub) _
  have drop := exact_drop R (support Q) (by rw [eq]; exact fun _ h _ => h)
  have loss := lost_nonneg (Q := R)
    (fun _ h => WitnessCore.live_degree k (by obtain ⟨_,e⟩ := h; exact e.2.1)) (support Q)
  change exc Q + 8 ≤ exc R
  omega

theorem omitted_gain {q : Nat} (k : K4Free G) (w : Witness G Q)
    (floor : WitnessCore.OrderFloor G q) (proper : order Q < supportSize G)
    (small : supportSize G < order Q + q) : exc Q + 8 ≤ exc (J G) := by
  unfold J
  rw [← WitnessCore.live_all]
  exact live_gain k w (fun _ _ => trivial) floor
    (by rw [WitnessCore.live_all]; exact proper)
    (by rw [WitnessCore.live_all]; exact small)

/-- This is the weaker historical individual inequality, independent of
the strict density and rank inputs at the upper counts. -/
def WeakDensity (G : Host) : Prop :=
  ∀ R, Witness G R → 14 * (order R : Int) ≤ 48 * exc R

/-- Apply the numerical gate at every surviving live state, keeping the
order and density assumptions on witnesses of the *original* host. -/
theorem live_density {P : Set67} (k : K4Free G) (floor : WitnessCore.OrderFloor G 21)
    (den : WeakDensity G) (bad : ¬ Colourable (inherited G P))
    (small : count (WitnessCore.live G P) ≤ 41) :
    21 ≤ count (WitnessCore.live G P) ∧ 8 ≤ exc (inherited G (WitnessCore.live G P)) ∧
    14 * (count (WitnessCore.live G P) : Int) ≤
      48 * exc (inherited G (WitnessCore.live G P)) := by
  obtain ⟨R,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  have lo : 21 ≤ order R := floor R w
  have sup := WitnessCore.supported_live w s
  have hi : order R ≤ count (WitnessCore.live G P) := count_mono sup
  have d := den R w
  have eight : 8 ≤ exc R := by
    have even : exc R = 2 * edges R - 8 * (order R : Int) := by unfold exc; rw [twice_edges]
    omega
  by_cases proper : order R < count (WitnessCore.live G P)
  · have := live_gain k w s floor proper (by omega)
    omega
  have sub : Sub R (inherited G (WitnessCore.live G P)) :=
    WitnessCore.sub_inherited_iff.mpr ⟨w.1,sup⟩
  have height : order (inherited G (WitnessCore.live G P)) ≤ count (WitnessCore.live G P) :=
    count_mono (fun _ ⟨_,e⟩ => e.2.1)
  have mono := twice_mono sub
  unfold exc at *
  omega

theorem initial_density (k : K4Free G) (cap : Cap G) (hh : 26 ≤ highCount G)
    (bad : ¬ Colourable (marked G)) (floor : WitnessCore.OrderFloor G 21)
    (den : WeakDensity G) :
    21 ≤ supportSize G ∧ 8 ≤ exc (J G) ∧ 14 * (supportSize G : Int) ≤ 48 * exc (J G) := by
  have b : ¬ Colourable (inherited G (fun _ => True)) :=
    fun h => bad (h.mono (fun _ _ e => ⟨e,trivial,trivial⟩))
  have sz : count (WitnessCore.live G (fun _ => True)) ≤ 41 := by
    rw [WitnessCore.live_all]
    change supportSize G ≤ 41
    have := support_bound k cap
    omega
  have t := live_density k floor den b sz
  rw [WitnessCore.live_all] at t
  exact t

/-- At most 14 units of internal excess force every individual
witness to span the active support. Removing *any* active vertex
therefore admits a good colouring with the original marks. -/
theorem terminal14 (k : K4Free G) (cap : Cap G) (hh : 26 ≤ highCount G)
    (floor : WitnessCore.OrderFloor G 21) (den : WeakDensity G)
    (small : exc (J G) ≤ 14) {v : V} (hv : active G v) :
    Colourable (inherited G (fun x => x ≠ v)) := by
  apply Classical.byContradiction
  intro notGood
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp notGood
  have proper : order Q < supportSize G :=
    count_lt (fun _ h => WitnessCore.support_sub_active w h) hv (fun h => s v h rfl)
  have := support_bound k cap
  have lo : 21 ≤ order Q := floor Q w
  have := den Q w
  have := omitted_gain k w floor proper (by omega)
  omega

/-- Loss against 1336 from a single terminal deletion at x.
The T56 refinement uses 4 · 322 and the payment 36 − 4y + 2q. -/
noncomputable def oneLoss (G : Host) (x : V) : Int :=
  12 + 4 * (5 - (bareDegree G x : Int)) - 2 * ((degree (J G) x : Int) - 8)

theorem oneLoss_bounds (k : K4Free G) (cap : Cap G) {x : V} (hx : active G x) :
    12 ≤ oneLoss G x ∧ oneLoss G x ≤ 32 := by
  have := minJ k x hx
  have := cross_le k hx
  have := split_active hx
  have := degree_le k cap x
  have := degree_split G x
  unfold oneLoss
  omega

/-- Direct graph bound for the cut column. The middle case needs the
integer fact that positive excess over 12 forces y ≥ 1 everywhere.
Using only the first moment in that case would be too weak. -/
theorem oneLoss_choice (k : K4Free G) (cap : Cap G) (size : 21 ≤ supportSize G) :
    ∃ x, active G x ∧ 12 ≤ oneLoss G x ∧ oneLoss G x ≤ 32 ∧
      (12 < oneLoss G x → 21 ≤ debt G) ∧
      21 * (oneLoss G x - 12) ≤ 4 * debt G - 2 * exc (J G) := by
  have someActive : ∃ v, active G v := by
    apply Classical.byContradiction
    intro no
    have z : supportSize G = 0 := count_empty fun v h => no ⟨v,h⟩
    omega
  obtain ⟨v,hv⟩ := someActive
  obtain ⟨x,hx,best⟩ := minimise (fun y => (oneLoss G y).toNat) (active G) v hv
  have mini (y) (hy : active G y) : oneLoss G x ≤ oneLoss G y := by
    have := oneLoss_bounds k cap hy
    have := best y hy
    omega
  have bounds := oneLoss_bounds k cap hx
  refine ⟨x,hx,bounds.1,bounds.2,?_,?_⟩
  · intro large
    suffices (supportSize G : Int) ≤ debt G by omega
    rw [supportSize,← indicator,debt_eq]
    apply Exterior41.total_le
    intro y
    by_cases h : active G y
    · have := mini y h
      have := minJ k y h
      unfold oneLoss at *
      simp only [keep,h,if_true]
      omega
    · simp [keep,h]
  · refine Int.le_trans (Int.mul_le_mul_of_nonneg_right
      (by omega : (21 : Int) ≤ supportSize G) (by omega : 0 ≤ oneLoss G x - 12)) ?_
    rw [supportSize,← total_keep,debt_eq,internal_eq k,← total_mul,← total_mul,← total_sub]
    apply Exterior41.total_le
    intro y
    by_cases h : active G y
    · have := mini y h
      simp only [keep,h,if_true]
      unfold oneLoss at *
      omega
    · simp [keep,h]

/-- Project the actual (t,e,d,L) directly against both published e8
price vectors. The cut defect is zero. This holds even if L is different
from the prefix maximum in the archived deletion table. -/
theorem cut_numerators {t e d L : Int} (size : 21 ≤ t) (lo : 8 ≤ e)
    (pay : e ≤ d) (positive : 12 < L → 21 ≤ d)
    (mean : 21 * (L - 12) ≤ 4 * d - 2 * e) :
    scale * (39 * L + 243) - 466249517 * t - 6259116567 * e -
      917647059 * d - 3894651140 ≤ -5 ∧
    scale * (39 * L + 243) - 479962458 * t - 6543816350 * e -
      917647059 * d - 1329081120 ≤ -10 := by
  unfold scale
  by_cases a : L ≤ 12
  · omega
  by_cases b : L ≤ 15
  · have := positive (by omega)
    omega
  omega

/-- No loss table, charge interpolation or density argument for
descendants is necessary for the first two e8 prices. -/
theorem e8_cut (k : K4Free G) (cap : Cap G) (hh : 26 ≤ highCount G)
    (bad : ¬ Colourable (marked G)) (floor : WitnessCore.OrderFloor G 21)
    (den : WeakDensity G) (small : exc (J G) ≤ 14) :
    ∃ x, active G x ∧ Colourable (inherited G (fun i => i ≠ x)) ∧
      scale * (39 * oneLoss G x + 3 * bonus (exc (J G))) -
        466249517 * (supportSize G : Int) - 6259116567 * exc (J G) -
        917647059 * debt G - 3894651140 ≤ -5 ∧
      scale * (39 * oneLoss G x + 3 * bonus (exc (J G))) -
        479962458 * (supportSize G : Int) - 6543816350 * exc (J G) -
        917647059 * debt G - 1329081120 ≤ -10 := by
  obtain ⟨size,lo,_⟩ := initial_density k cap hh bad floor den
  obtain ⟨x,hx,_,_,positive,mean⟩ := oneLoss_choice k cap size
  refine ⟨x,hx,terminal14 k cap hh floor den small hx,?_⟩
  have bonus_eq : 3 * bonus (exc (J G)) = 243 := by
    rw [bonus,if_pos (by omega)]
    decide
  rw [bonus_eq]
  exact cut_numerators (by omega) lo (internal_le_debt k cap) positive mean

def deleted (x : V) : Set67 := fun v => v ≠ x

theorem deleted_count (x : V) : count (deleted x) = 66 := by
  have lo := count_cover_le (S := deleted x) (T := fun v => v = x)
    (U := fun _ => True) (fun v _ => (Classical.em (v = x)).symm)
  have hi := count_disjoint_le (S := deleted x) (T := fun v => v = x)
    (U := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ h => h)
  rw [count_singleton,count_all] at lo hi
  omega

private theorem comparison_bare {P : Set67} {F : Host} (ok : ComparisonOK G P F)
    {x y : V} (hx : P x) (hy : P y) (b : Bare G x y) : F.adj x y := by
  apply Classical.byContradiction
  intro no
  have safe : Safe G (fun z => z = x ∨ z = y) := by
    apply ok.safe
    · rintro _ (rfl|rfl) <;> assumption
    · rintro _ _ (rfl|rfl) (rfl|rfl) e
      · exact F.loopless _ e
      · exact no e
      · exact no (F.symm e)
      · exact F.loopless _ e
  exact safe.2 x (.inl rfl) y (.inr rfl) b

private theorem comparison_cap {P : Set67} {F : Host} (cap : Cap G)
    (ok : ComparisonOK G P F) (x : V) : into F P x ≤ 13 :=
  cap _ (ok.safe (fun v => P v ∧ F.adj x v) (fun _ h => h.1)
    (fun i j u v e => ok.triangleFree x i j ⟨u.2,e,F.symm v.2⟩))

/-- The surviving comparison pays every original bare fee, except for
at most seven at each bare neighbour of the deleted low. -/
theorem fee_after (k : K4Free G) (cap : Cap G) {x : V} (hx : active G x)
    {F : Host} (ok : ComparisonOK G (deleted x) F) :
    psi G ≤ Exterior41.total (fun v => keep (deleted x v) (theta (into F (deleted x) v))) + 35 := by
  have low := WitnessCore.active_low k cap hx
  have bound : psi G ≤
      Exterior41.total (fun v => keep (deleted x v) (theta (into F (deleted x) v))) +
      (bareDegree G x : Int) * 7 := by
    rw [bareDegree,← total_keep,← total_add]
    apply Exterior41.total_le
    intro v
    by_cases ne : v = x
    · subst v
      have no : ¬ Bare G x x := fun e => G.loopless _ e.1
      simp [keep,deleted,no,theta,show bareDegree G x ≠ 11 by omega,
        show bareDegree G x ≠ 12 by omega,show bareDegree G x ≠ 13 by omega]
    have hi := comparison_cap cap ok v
    have rev (h : Bare G v x) : Bare G x v :=
      ⟨G.symm h.1,fun ⟨z,a,b⟩ => h.2 ⟨z,b,a⟩⟩
    have inc (z) (b : Bare G v z) (nz : z ≠ x) :
        deleted x z ∧ F.adj v z := ⟨nz,comparison_bare ok ne nz b⟩
    have here : deleted x v := ne
    by_cases b : Bare G x v
    · have bd : bareDegree G v ≤ into F (deleted x) v + count (fun z => z = x) := by
        apply count_cover_le
        intro z e
        by_cases hz : z = x
        · exact .inr hz
        · exact .inl (inc z e hz)
      rw [count_singleton] at bd
      simp only [keep,here,b,if_true,theta]
      omega
    · have bd : bareDegree G v ≤ into F (deleted x) v :=
        count_mono fun z e => inc z e (fun h => b (rev (h ▸ e)))
      simp only [keep,here,b,if_true,if_false,theta]
      omega
  omega

/-- Lean 21's smallThree, first conjunct, with the fee at the comparison
degree. These are the only comparison floors needed for the direct e8 cut. -/
def Weighted66 (G : Host) : Prop :=
  ∀ P F, ComparisonOK G P F → count P = 66 →
    16698 + Exterior41.total (fun v => keep (P v) (theta (into F P v))) ≤ 26 * mass F P P

/-- Lean 24's remaining leaf and star payment after a single deletion.
Both comparison graphs must be on the same remaining 66 labels. -/
def Pair66 (G : Host) (r : V → Nat) : Prop :=
  ∀ x, active G x → Colourable (inherited G (deleted x)) →
    ∃ R B, ComparisonOK G (deleted x) R ∧ ComparisonOK G (deleted x) B ∧
      3 * (mass R (deleted x) (deleted x) + mass B (deleted x) (deleted x) +
        48 - oneLoss G x) ≤ width3 G r

theorem one_row (k : K4Free G) (cap : Cap G) {r : V → Nat}
    (fl : Weighted66 G) (pair : Pair66 G r) (small : exc (J G) ≤ 14)
    {x : V} (hx : active G x) (good : Colourable (inherited G (deleted x))) :
    DeletionRow G r true (oneLoss G x) := by
  obtain ⟨R,B,a,b,paid⟩ := pair x hx good
  have := fl _ _ a (deleted_count x)
  have := fl _ _ b (deleted_count x)
  have := fee_after k cap hx a
  have := fee_after k cap hx b
  unfold DeletionRow
  rw [if_pos rfl,bonus,if_pos (by omega)]
  omega

end Erdos151.Order67.LowerPrices
