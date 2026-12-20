import order67_lean.master.ContactFloor

/-! Reverse transfers at a low root with tight repair columns.
Two outsiders sharing a repair anchor need two common supports among
the root's bare neighbours. Each then returns at least two units.
If one returns only two, its other anchor forces a third outsider. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices LowerPrices.Pay
open scoped Classical

variable {G : Host} {v x y i a : V} {A : Set67}

def CleanSupports (G : Host) (v : V) : Prop :=
  ∀ a x y, G.adj v a → outsider G v x → outsider G v y → G.adj x a → G.adj y a →
    G.adj x y → ¬ central G v x a → ¬ central G v y a → Bare G v a

def FullColumns (G : Host) (v : V) : Prop :=
  ∀ i, G.adj v i → Exterior41.total (fun x => weightAt G v x i) = 2

theorem full_repair (col : FullColumns G v) (hi : G.adj v i) :
    ∃ p, repair G v p i := by
  apply Classical.byContradiction
  intro no
  have := col i hi
  have off (x) : ¬ repair G v x i := fun r => no ⟨x,r⟩
  simp [weightAt,keep,off] at this

theorem repair_mate (col : FullColumns G v) (r : repair G v x i) (n : ¬ Bare G x i) :
    ∃ y, repair G v y i ∧ x ≠ y := by
  apply Classical.byContradiction
  intro no
  have t : Exterior41.total (fun z => weightAt G v z i) = count (fun z => z = x) := by
    rw [← indicator]
    apply total_congr
    intro z
    by_cases e : z = x
    · subst z
      simp [weightAt,keep,r,n]
    have nr : ¬ repair G v z i := fun h => no ⟨z,h,Ne.symm e⟩
    simp [weightAt,keep,nr,e]
  rw [count_singleton,col i r.2.1] at t
  contradiction

theorem repair_joint (cap : Cap G) (s : Safe G A) (size : 12 ≤ count A)
    (fx : fits G A x) (fy : fits G A y) (ox : ¬ A x) (oy : ¬ A y)
    (ne : x ≠ y) (mark : ¬ Bare G x y) :
    ∃ a, A a ∧ G.adj x a ∧ G.adj y a := by
  apply Classical.byContradiction
  intro no
  have fits' : fits G (fun z => z = y ∨ A z) x := by
    constructor
    · rintro z (rfl|hz)
      · exact mark
      exact fx.1 _ hz
    rintro j (rfl|hj) l (rfl|hl) h
    · exact G.loopless _ h.2.1
    · exact no ⟨_,hl,G.symm h.2.2,h.2.1⟩
    · exact no ⟨_,hj,h.1,G.symm h.2.1⟩
    exact fx.2 _ hj _ hl h
  have bound := cap _ (safe_fit (safe_fit s fy) fits')
  have first := add_one oy
  have second := add_one (A := fun z => z = y ∨ A z) (x := x)
    (fun h => h.elim ne ox)
  have : count A + 2 ≤ 13 := Nat.le_trans (Nat.succ_le_succ first) (Nat.le_trans second bound)
  omega

theorem repair_clean (k : K4Free G) (clean : CleanSupports G v)
    (r : repair G v x i) (t : repair G v y i) (xy : G.adj x y)
    (va : G.adj v a) (ai : a ≠ i) (xa : G.adj x a) (ya : G.adj y a) : Bare G v a := by
  have off : ¬ G.adj a i :=
    fun e => k a x y i (G.symm xa) (G.symm ya) e ⟨xy,t.2.2.1,G.symm r.2.2.1⟩
  have zero (z : V) (h : repair G v z i) : ¬ central G v z a := by
    rintro ⟨_,za,u,vu,zu,au⟩
    exact h.2.2.2.2 a ⟨va,ai⟩ u ⟨vu,fun e => off (e ▸ au)⟩ ⟨za,au,G.symm zu⟩
  exact clean _ _ _ va r.1 t.1 xa ya xy (zero x r) (zero y t)

theorem repair_triangle (k : K4Free G) (cap : Cap G) (d : degree G v = 13)
    (r : repair G v x i) (notBare : ¬ Bare G x i) :
    ∃ j, G.adj v j ∧ G.adj x j ∧ G.adj i j := by
  apply Classical.byContradiction
  intro no
  have f : fits G (G.adj v) x := by
    constructor
    · intro j h
      by_cases e : j = i
      · exact e.symm ▸ notBare
      exact r.2.2.2.1 _ ⟨h,e⟩
    intro j h l hl t
    by_cases a : j = i
    · subst j; exact no ⟨l,hl,G.symm t.2.2,t.2.1⟩
    by_cases b : l = i
    · subst l; exact no ⟨j,h,t.1,G.symm t.2.1⟩
    exact r.2.2.2.2 _ ⟨h,a⟩ _ ⟨hl,b⟩ t
  have h : degree G v < 13 := Nat.lt_of_lt_of_le (add_one r.1.2)
    (cap _ (safe_fit (safe_neighbourhood k v) f))
  omega

theorem repair_twice (k : K4Free G) (cap : Cap G) (d : degree G v = 13)
    (col : FullColumns G v) (clean : CleanSupports G v)
    (r : repair G v x i) (t : repair G v y i) (ne : x ≠ y) :
    ∃ a b, a ≠ b ∧ Bare G v a ∧ Bare G v b ∧
      G.adj x a ∧ G.adj y a ∧ G.adj x b ∧ G.adj y b := by
  let S := fun z => G.adj v z ∧ z ≠ i
  have s : Safe G S := ⟨fun u h j p l q => k v u j l h.1 p.1 q.1,
    fun _ h _ p e => e.2 ⟨v,h.1,p.1⟩⟩
  have twelve : 12 ≤ count S := by
    have bound : degree G v ≤ count S + count (fun t => t = i) := by
      apply count_cover_le
      intro z vz
      by_cases eq : z = i
      · exact .inr eq
      exact .inl ⟨vz,eq⟩
    rw [count_singleton] at bound
    omega
  have xy := pair_adj k cap d r t ne
  have mark : ¬ Bare G x y := fun e => e.2 ⟨i,G.symm r.2.2.1,G.symm t.2.2.1⟩
  obtain ⟨a,ha,xa,ya⟩ := repair_joint cap s twelve r.2.2.2 t.2.2.2
    (fun h => r.1.2 h.1) (fun h => t.1.2 h.1) ne mark
  have ba := repair_clean k clean r t xy ha.1 ha.2 xa ya
  obtain ⟨p,hp⟩ := full_repair col ha.1
  have bp : Bare G p a := by
    refine ⟨hp.2.2.1,?_⟩
    intro no
    obtain ⟨u,vu,_,au⟩ := repair_triangle k cap d hp (fun b => b.2 no)
    exact ba.2 ⟨u,G.symm vu,G.symm au⟩
  let T := fun z => S z ∧ z ≠ a
  let W := fun z => z = p ∨ T z
  have sw : Safe G W := by
    apply safe_fit (A := T)
    · exact ⟨fun _ h _ l _ b => s.1 _ h.1 _ l.1 _ b.1,fun _ h _ l => s.2 _ h.1 _ l.1⟩
    exact ⟨fun _ h => hp.2.2.2.1 _ ⟨h.1.1,h.2⟩,
      fun _ h _ u => hp.2.2.2.2 _ ⟨h.1.1,h.2⟩ _ ⟨u.1.1,u.2⟩⟩
  have many : 12 ≤ count W := by
    have lower : count S ≤ count T + count (fun z => z = a) := by
      apply count_cover_le
      intro z h
      by_cases e : z = a
      · exact .inr e
      exact .inl ⟨h,e⟩
    rw [count_singleton] at lower
    have up : count T < count W := add_one (fun h => hp.1.2 h.1.1)
    omega
  have fit (z : V) (rz : repair G v z i) (za : G.adj z a) (notBare : ¬ Bare G z a) :
      fits G W z ∧ ¬ W z ∧ ¬ G.adj z p := by
    have off : ¬ G.adj z p := fun e => bp.2 ⟨z,e,za⟩
    refine ⟨⟨?_,?_⟩,fun u => u.elim (fun eq => notBare (eq.symm ▸ bp))
      (fun h => rz.1.2 h.1.1),off⟩
    · rintro l (rfl|h) b
      · exact off b.1
      exact rz.2.2.2.1 _ h.1 b
    rintro l (rfl|h) u (rfl|b) e
    · exact off e.1
    · exact off e.1
    · exact off (G.symm e.2.2)
    exact rz.2.2.2.2 _ h.1 _ b.1 e
  obtain ⟨fx,ox,off⟩ := fit x r xa (fun b => b.2 ⟨y,G.symm xy,ya⟩)
  obtain ⟨fy,oy,_⟩ := fit y t ya (fun b => b.2 ⟨x,xy,xa⟩)
  obtain ⟨b,hb,xb,yb⟩ := repair_joint cap sw many fx fy ox oy ne mark
  have bt : T b := hb.resolve_left (fun e => off (e ▸ xb))
  exact ⟨a,b,bt.2.symm,ba,repair_clean k clean r t xy bt.1.1 bt.1.2 xb yb,xa,ya,xb,yb⟩

theorem repair_reverse (k : K4Free G) (cap : Cap G) (low : ¬ high G v) (d : degree G v = 13)
    (col : FullColumns G v) (clean : CleanSupports G v)
    (r : repair G v x i) (t : repair G v y i) (ne : x ≠ y) :
    2 ≤ U G v x ∧ (U G v x : Int) ≤ charge G x v := by
  obtain ⟨a,b,ab,ba,bb,xa,ya,xb,yb⟩ := repair_twice k cap d col clean r t ne
  have xy := pair_adj k cap d r t ne
  obtain ⟨j,vj,xj,ij⟩ := repair_triangle k cap d r (fun h => h.2 ⟨y,G.symm xy,t.2.2.1⟩)
  have lo : 2 ≤ U G v x := two_vertices (S := central G v x)
    (y := i) (z := j) ⟨r.2.1,r.2.2.1,j,vj,xj,ij⟩
    ⟨vj,xj,i,r.2.1,r.2.2.1,G.symm ij⟩ (fun e => G.loopless _ (e ▸ ij))
  have rev : 2 ≤ B G x v := two_vertices (S := fun z => G.adj x z ∧ Bare G v z)
    ⟨xa,ba⟩ ⟨xb,bb⟩ ab
  have flip : U G x v = U G v x := by
    apply congrArg count
    funext z
    exact propext ⟨fun ⟨xz,vz,u,xu,vu,zu⟩ => ⟨vz,xz,u,vu,xu,zu⟩,
      fun ⟨vz,xz,u,vu,xu,zu⟩ => ⟨xz,vz,u,xu,vu,zu⟩⟩
  let P := fun z => z = a ∨ z = b ∨ z = y
  have three : 3 ≤ count P := by
    have l : 2 ≤ count (fun z => z = b ∨ z = y) :=
      two_vertices (y := b) (z := y) (.inl rfl) (.inr rfl) (fun e => G.loopless _ (e ▸ yb))
    have u : count (fun z => z = b ∨ z = y) < count P :=
      add_one (fun h => h.elim ab (fun e => G.loopless _ (e ▸ ya)))
    omega
  have many : 5 ≤ degree (marked G) x := by
    have total : U G v x + count P ≤ degree (marked G) x := by
      apply count_disjoint_le
      · rintro z ⟨_,xz,u,_,xu,zu⟩
        exact ⟨xz,u,G.symm xu,G.symm zu⟩
      · rintro z (rfl|rfl|rfl)
        · exact ⟨xa,y,G.symm xy,ya⟩
        · exact ⟨xb,y,G.symm xy,yb⟩
        exact ⟨xy,i,G.symm r.2.2.1,G.symm t.2.2.1⟩
      · rintro z ⟨vz,_,u,vu,_,zu⟩ (rfl|rfl|rfl)
        · exact ba.2 ⟨u,G.symm vu,G.symm zu⟩
        · exact bb.2 ⟨u,G.symm vu,G.symm zu⟩
        exact t.1.2 vz
    omega
  have out : outsider G x v := ⟨r.1.1.symm,fun e => r.1.2 (G.symm e)⟩
  refine ⟨lo,?_⟩
  rw [charge,keep,if_pos ⟨many,out,low⟩,Pay.cost,flip]
  omega

theorem reverse_total (v : V) (ne : x ≠ y) {z : V} (xz : x ≠ z) (yz : y ≠ z) :
    charge G x v + charge G y v + charge G z v ≤ outgoing G v := by
  have le : Exterior41.total (fun i => keep (i = x) (charge G x v) +
      keep (i = y) (charge G y v) + keep (i = z) (charge G z v)) ≤ outgoing G v := by
    apply Exterior41.total_le
    intro i
    by_cases a : i = x
    · subst i; simp [keep,ne,xz]
    by_cases b : i = y
    · subst i; simp [keep,a,yz]
    by_cases c : i = z
    · subst i; simp [keep,a,b]
    simp [keep,a,b,c,charge]
    split <;> omega
  rw [total_add,total_add,total_keep,total_keep,total_keep,
    count_singleton,count_singleton,count_singleton] at le
  omega

theorem reverse_cheap (k : K4Free G) (cap : Cap G) (low : ¬ high G v) (d : degree G v = 13)
    (col : FullColumns G v) (clean : CleanSupports G v)
    (r : repair G v x i) (t : repair G v y i) (ne : x ≠ y) (cheap : U G v x = 2) :
    6 ≤ outgoing G v := by
  have xy := pair_adj k cap d r t ne
  obtain ⟨j,vj,xj,ij⟩ := repair_triangle k cap d r (fun h => h.2 ⟨y,G.symm xy,t.2.2.1⟩)
  have other : repair G v x j := by
    refine ⟨r.1,vj,xj,?_,?_⟩
    · intro a ha
      by_cases e : a = i
      · subst a
        exact fun h => h.2 ⟨j,G.symm xj,G.symm ij⟩
      exact r.2.2.2.1 _ ⟨ha.1,e⟩
    intro a ha b hb tri
    obtain ⟨ca,cb⟩ := endpoints ha.1 hb.1 tri
    let S := fun z => central G v x z ∧ z ≠ j
    have lt : count S < U G v x :=
      count_lt (fun _ h => h.1) (v := j) ⟨vj,xj,i,r.2.1,r.2.2.1,G.symm ij⟩
        (fun h => h.2 rfl)
    have two : 2 ≤ count S := two_vertices (y := a) (z := b)
      ⟨ca,ha.2⟩ ⟨cb,hb.2⟩ (fun e => G.loopless _ (e ▸ tri.2.1))
    omega
  obtain ⟨z,hz,xz⟩ := repair_mate col other (fun h => h.2 ⟨i,G.symm r.2.2.1,ij⟩)
  have yz : y ≠ z := by
    intro e
    subst z
    exact k x y i j xy r.2.2.1 xj ⟨t.2.2.1,ij,G.symm hz.2.2.1⟩
  have := repair_reverse k cap low d col clean r t ne
  have := repair_reverse k cap low d col clean t r ne.symm
  have := repair_reverse k cap low d col clean hz other xz.symm
  have := reverse_total (G := G) v ne xz yz
  omega

theorem split_repairs (k : K4Free G) (cap : Cap G) (low : ¬ high G v) (d : degree G v = 13)
    (col : FullColumns G v) (clean : CleanSupports G v) :
    (∀ i, G.adj v i → ∃ p, repair G v p i ∧ Bare G p i) ∨ 6 ≤ outgoing G v := by
  by_cases all : ∀ i, G.adj v i → ∃ p, repair G v p i ∧ Bare G p i
  · exact .inl all
  right
  apply Int.le_of_not_gt
  intro no
  apply all
  intro i hi
  obtain ⟨x,hx⟩ := full_repair col hi
  by_cases b : Bare G x i
  · exact ⟨x,hx,b⟩
  obtain ⟨y,hy,ne⟩ := repair_mate col hx b
  have large : U G v x ≠ 2 :=
    fun eq => Int.not_lt_of_ge (reverse_cheap k cap low d col clean hx hy ne eq) no
  have large' : U G v y ≠ 2 :=
    fun eq => Int.not_lt_of_ge (reverse_cheap k cap low d col clean hy hx ne.symm eq) no
  have := repair_reverse k cap low d col clean hx hy ne
  have := repair_reverse k cap low d col clean hy hx ne.symm
  have := reverse_total (G := G) v ne hx.1.1 hy.1.1
  have zero : charge G v v = 0 := by simp [charge,keep,outsider]
  omega

end Erdos151.Order67.Master
