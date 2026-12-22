import order67_lean.lower33.Lower33
import order67_lean.lowerprices.Catalog
import order67_lean.lowerprices.Units

/-! Real graph indices for the historical live prices, including compatibility
of bare incidences. Link and contact hypotheses are local to one host. -/
namespace Erdos151.Order67.LowerPrices
open Reduction Exterior41
open scoped Classical

variable {G : Host} {k : V → Nat} {x y : V}

noncomputable def highBare (G : Host) (x : V) : Nat :=
  count fun y => Bare G x y ∧ 6 ≤ bareDegree G y

noncomputable def key (G : Host) (x : V) : Key :=
  ⟨bareDegree G x,highBare G x,decide (active G x),degree G x == bareDegree G x⟩

theorem highBare_le (G : Host) (x : V) : highBare G x ≤ bareDegree G x :=
  count_mono fun _ h => h.1

theorem key_high (G : Host) (x : V) :
    (key G x).high = true ↔ 6 ≤ bareDegree G x := by exact decide_eq_true_iff

theorem key_active (G : Host) (x : V) :
    (key G x).a = true ↔ active G x := by simp [key]

theorem key_pure (G : Host) (x : V) :
    (key G x).pure = true ↔ degree (marked G) x = 0 := by
  have := degree_split G x
  simp only [key,beq_iff_eq]
  omega

private theorem accepts_bare (e : Bare G x y) : accepts (key G x) (key G y) = true := by
  unfold accepts
  split
  next h =>
    have edge : Bare G x y ∧ 6 ≤ bareDegree G y := ⟨e,(key_high G y).mp h⟩
    have positive := count_mono (S := fun z => z = y)
      (T := fun z => Bare G x z ∧ 6 ≤ bareDegree G z) (fun _ eq => eq.symm ▸ edge)
    rw [count_singleton] at positive
    exact decide_eq_true positive
  next h =>
    exact decide_eq_true (count_lt (fun _ h => h.1) e (fun he => h ((key_high G y).mpr he.2)))

theorem bare_compatible (e : Bare G x y) : compatible (key G x) (key G y) = true := by
  have f : Bare G y x := ⟨G.symm e.1,fun ⟨z,a,b⟩ => e.2 ⟨z,b,a⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨accepts_bare e,accepts_bare f⟩

theorem marked_mixed (e : (marked G).adj x y) : (key G x).pure = false := by
  have pos : 0 < degree (marked G) x := WitnessCore.support_iff_degree_pos.mp ⟨y,e⟩
  exact Bool.eq_false_iff.mpr (fun h => (Nat.ne_of_gt pos) ((key_pure G x).mp h))

/-- Independent retention in the ambient marked link. -/
def Retains (G : Host) (x : V) (k : Nat) : Prop :=
  ∃ I : Set67, count I = k ∧ (∀ y, I y → (marked G).adj x y) ∧
    ∀ ⦃i j⦄, I i → I j → ¬ G.adj i j

private theorem exhausted {S : Set67} {i j l : V} (si : S i) (sj : S j) (sl : S l)
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (small : count S ≤ 3) :
    ∀ z, S z → z = i ∨ z = j ∨ z = l := by
  let P : Set67 := fun z => z = i ∨ z = j
  let T : Set67 := fun z => P z ∨ z = l
  have a : count (fun z => z = i) < count P :=
    count_lt (fun _ h => Or.inl h) (Or.inr rfl : P j) (Ne.symm ij)
  rw [count_singleton] at a
  have b : count P < count T := count_lt (fun _ h => Or.inl h)
    (Or.inr rfl : T l) (fun h => h.elim (Ne.symm il) (Ne.symm jl))
  have sub : ∀ z, T z → S z := by rintro z ((rfl|rfl)|rfl) <;> assumption
  intro z sz
  apply Classical.byContradiction
  intro none
  have := count_lt sub sz (fun h => none (or_assoc.mp h))
  omega

/-- A witness through x must omit four of its neighbours from any
independent side. With three exceptions the only difficult possibility is
a two-edge path. Its centre cannot see the independent side, since every
witness spoke has two distinct common neighbours. -/
theorem independent_gap (h4 : K4Free G) (hx : active G x) {r : Nat}
    (ret : Retains G x r) : r+4 ≤ degree (marked G) x := by
  obtain ⟨Q,w,s⟩ := WitnessCore.active_iff.mp hx
  obtain ⟨I,rfl,sub,ind⟩ := ret
  let S := fun z => Q.adj x z ∧ ¬ I z
  have bound : count I + count S ≤ degree (marked G) x :=
    count_disjoint_le sub (fun _ h => w.1 h.1) (fun _ i h => h.2 i)
  apply Nat.le_of_not_gt
  intro few
  have small : count S ≤ 3 := by omega
  have no := WitnessCore.no_split w.2 s
  have independent : ∀ ⦃i j⦄, I i → I j → ¬ Q.adj i j :=
    fun _ _ a b e => ind a b (w.1 e).1
  have tri : K4Free Q := h4.mono (w.1.trans (marked_sub G))
  have ne : ∀ ⦃i j⦄, Q.adj i j → i ≠ j := fun _ _ e h => Q.loopless _ (h ▸ e)
  by_cases path : ∃ i j l, S i ∧ S j ∧ S l ∧ Q.adj i j ∧ Q.adj j l ∧ i ≠ l
  · obtain ⟨i,j,l,si,sj,sl,ij,jl,il⟩ := path
    have all := exhausted si sj sl (ne ij) il (ne jl) small
    have miss (a : V) (xa : Q.adj x a) (ia : I a) (aj : Q.adj a j) : False := by
      have unique (z : V) (xz : Q.adj x z) (az : Q.adj a z) : z = j := by
        rcases all z ⟨xz,fun iz => independent ia iz az⟩ with rfl|eq|rfl
        · exact (tri x a z j xa xz sj.1 ⟨az,ij,Q.symm aj⟩).elim
        · exact eq
        · exact (tri x a j z xa sj.1 xz ⟨aj,jl,Q.symm az⟩).elim
      obtain ⟨u,v,d,xu,au,xv,av⟩ := w.2.two_triangles xa
      exact d ((unique u xu au).trans (unique v xv av).symm)
    let f := fun a => decide (a = i ∨ a = l)
    have side {a : V} (xa : Q.adj x a) (fa : f a = false) : I a ∨ a = j := by
      by_cases h : I a
      · exact Or.inl h
      simp [f] at fa
      exact Or.inr (((all a ⟨xa,h⟩).resolve_left fa.1).resolve_right fa.2)
    apply no
    refine ⟨f,?_⟩
    intro a b _ _ xa xb ab e
    exfalso
    by_cases fa : f a = false
    · rcases side xa fa with ia|rfl <;> rcases side xb (e.symm.trans fa) with ib|rfl
      · exact independent ia ib ab
      · exact miss a xa ia ab
      · exact miss b xb ib (Q.symm ab)
      · exact Q.loopless _ ab
    · have fb := e.symm.trans (show f a = true by simpa using fa)
      have aa : a = i ∨ a = l := of_decide_eq_true (show f a = true by simpa using fa)
      have bb : b = i ∨ b = l := of_decide_eq_true fb
      have notil : ¬ Q.adj i l := fun t => tri x i j l si.1 sj.1 sl.1 ⟨ij,jl,Q.symm t⟩
      rcases aa with rfl|rfl <;> rcases bb with rfl|rfl
      · exact Q.loopless _ ab
      · exact notil ab
      · exact notil (Q.symm ab)
      · exact Q.loopless _ ab
  · have uniq {a b c} (sa : S a) (sb : S b) (sc : S c) (ba : Q.adj b a)
        (bc : Q.adj b c) : a = c :=
      Classical.byContradiction fun d => path ⟨a,b,c,sa,sb,sc,Q.symm ba,bc,d⟩
    have same {a b} (xa : Q.adj x a) (xb : Q.adj x b) (ab : Q.adj a b)
        (e : decide (I a) = decide (I b)) : S a ∧ S b := by
      have iff : I a ↔ I b := by simpa using e
      exact ⟨⟨xa,fun t => independent t (iff.mp t) ab⟩,
        ⟨xb,fun t => independent (iff.mpr t) t ab⟩⟩
    apply no
    refine ⟨fun a => decide (I a),?_⟩
    intro i j l m xi xj ij e xl xm lm f
    obtain ⟨si,sj⟩ := same xi xj ij e
    obtain ⟨sl,sm⟩ := same xl xm lm f
    by_cases a : i = l
    · subst l
      exact Or.inl ⟨rfl,uniq sj si sm ij lm⟩
    by_cases b : j = l
    · subst l
      exact Or.inr ⟨uniq si sj sm (Q.symm ij) lm,rfl⟩
    rcases exhausted si sj sl (ne ij) a b small m sm with rfl|rfl|rfl
    · exact Or.inr ⟨rfl,uniq sj si sl ij (Q.symm lm)⟩
    · exact Or.inl ⟨uniq si sj sl (Q.symm ij) (Q.symm lm),rfl⟩
    · exact (Q.loopless _ lm).elim

/-- The numerical profile filter follows from the completion bounds and
the chosen independent vertices in the same marked neighbourhood. -/
theorem Links.linkOK_of_retains (L : Links G k) (ret : Retains G x (k x)) :
    linkOK (degree (marked G) x) (k x) = true := by
  obtain ⟨I,size,sub,ind⟩ := ret
  have le : count I ≤ degree (marked G) x := count_mono sub
  by_cases h : degree (marked G) x = 0
  · simp [linkOK,h,show k x = 0 by omega]
  obtain ⟨y,e⟩ := WitnessCore.support_iff_degree_pos.mpr (Nat.pos_of_ne_zero h)
  have pos : 0 < k x := by
    have low := L.minDegree x y e
    have high := L.maxDegree x y e
    simp only [linkDelta,h,if_false] at low
    exact Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_trans low high)
  have lt : k x < degree (marked G) x := by
    rw [← size]
    by_cases hy : I y
    · obtain ⟨z,zx,zy⟩ := e.2
      have m : (marked G).adj x z := ⟨G.symm zx,y,G.symm e.1,G.symm zy⟩
      exact count_lt sub m (fun iz => ind iz hy zy)
    · exact count_lt sub e hy
  have upper : 2 * edges (L.F x) ≤ ((degree (marked G) x * k x : Nat) : Int) := by
    rw [← twice_edges,← sum_degree,Int.natCast_mul,degree,← total_keep]
    apply Exterior41.total_le
    intro z
    by_cases t : (marked G).adj x z
    · simpa [keep,t] using L.maxDegree x z t
    · have zero : degree (L.F x) z = 0 := count_empty fun i w => t (L.onLink x z i w)
      simp [keep,t,zero]
  have lb : basicFloor (degree (marked G) x) (k x) ≤
      linkFloor (degree (marked G) x) (k x) := by
    unfold linkFloor
    dsimp only
    split
    · exact Nat.le_max_left _ _
    · exact Nat.le_refl _
  have floor := L.floor x
  unfold linkOK
  rw [if_neg h]
  exact decide_eq_true ⟨pos,lt,Nat.le_trans (L.minDegree x y e) (L.maxDegree x y e),by omega⟩

/-- Local graph inputs for the vertex catalogue. These involve no price,
loss, score bound or high-count conclusion. -/
structure LocalProfile (G : Host) (k : V → Nat) : Prop where
  retention : ∀ x, Retains G x (k x)
  link : ∀ x, linkOK (degree (marked G) x) (k x) = true
  eleven : ∀ x, 11 ≤ bareDegree G x + k x → bareDegree G x - highBare G x ≤ 6
  twelve : ∀ x, 12 ≤ bareDegree G x + k x → bareDegree G x - highBare G x ≤ 5
  raw : ∀ x, contacts (degree G x) (bareDegree G x) ≤
    2 * (4 * (bareDegree G x - highBare G x) + 12 * highBare G x + 11 * degree (marked G) x)
  five : ∀ x, active G x → bareDegree G x = 5 → 3 ≤ highBare G x

private theorem contact_lower {b d : Nat} (bb : 8 ≤ b) (bd : b ≤ d) (hd : d ≤ 13) :
    24*d ≤ contacts d b + 126 := by
  have all : (List.range 14).all (fun i =>
      (List.range 14).all (fun j =>
        decide (i < 8 ∨ j < i ∨ 24*j ≤ contacts j i + 126))) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at all
  exact ((all b (by omega) d (by omega)).resolve_left (by omega)).resolve_left (by omega)

private theorem eligible_of_legal {p : Key} {d r : Nat} (bound : d ≤ 13)
    (ok : legal p d r = true) : eligible p = true := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    Bool.or_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨bd,tb⟩,pure⟩,link⟩,eleven,twelve,raw⟩,live⟩ := ok
  have seven : p.b - p.t ≤ 7 := by
    by_cases b : 8 ≤ p.b
    · have := contact_lower b bd bound
      omega
    · omega
  unfold eligible
  split
  next a =>
    obtain ⟨height,_,five⟩ := live.resolve_left (by simp [a])
    have off : p.pure = false := by simp [pure,show d ≠ p.b by omega]
    simp only [off,Bool.not_false,Bool.true_and,decide_eq_true_eq]
    exact ⟨by omega,five⟩
  next =>
    split
    · exact decide_eq_true (by omega)
    next mix =>
      have ne : d ≠ p.b := fun e => mix (by simp [pure,e])
      unfold linkOK at link
      rw [if_neg (show d-p.b ≠ 0 by omega)] at link
      obtain ⟨_,_,_,_⟩ := of_decide_eq_true link
      exact decide_eq_true (by omega)

theorem mem_groups {p : Key} {d r : Nat} (bound : d ≤ 13) (ok : legal p d r = true) :
    p ∈ groups := by
  have elig := eligible_of_legal bound ok
  have bounds : p.b ≤ d ∧ p.t ≤ p.b := by
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1.1.1.1
  unfold groups
  refine List.mem_flatMap.mpr ⟨p.b,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨p.t,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_filter.mpr ⟨?_,elig⟩
  obtain ⟨b,t,a,pure⟩ := p
  cases a <;> cases pure <;> simp [eligible] at elig ⊢

theorem legal_of_graph (h4 : K4Free G) (prof : LocalProfile G k) (v : V) :
    legal (key G v) (degree G v) (k v) = true := by
  have part := degree_split G v
  have diff : degree G v - bareDegree G v = degree (marked G) v := by omega
  simp only [legal,key,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,diff]
  refine ⟨⟨⟨⟨decide_eq_true ⟨by omega,highBare_le G v⟩,trivial⟩,prof.link v⟩,?_,?_,prof.raw v⟩,?_⟩
  · have := prof.eleven v; omega
  · have := prof.twelve v; omega
  · by_cases a : active G v
    · have h := independent_gap h4 a (prof.retention v)
      obtain ⟨Q,w,s⟩ := WitnessCore.active_iff.mp a
      have height := Nat.le_trans (WitnessCore.witness_degree h4 w s) (degree_mono w.1 v)
      have five := prof.five v a
      simp only [a,decide_true,Bool.not_true,Bool.false_or,decide_eq_true_eq]
      exact ⟨height,h,by omega⟩
    · simp [a]

/-- Every original vertex supplies one of the enumerated groups and one of
that group's degree/link choices. The empty link is included. -/
theorem listed (h4 : K4Free G) (cap : Cap G) (h : LocalProfile G k) (x : V) :
    key G x ∈ groups ∧ (degree G x, k x) ∈ variants (key G x) := by
  have ok := legal_of_graph h4 h x
  have bound := degree_le h4 cap x
  refine ⟨mem_groups bound ok,List.mem_flatMap.mpr ⟨degree G x,List.mem_range.mpr (by omega),?_⟩⟩
  refine List.mem_map.mpr ⟨k x,List.mem_filter.mpr ⟨List.mem_range.mpr ?_,ok⟩,rfl⟩
  obtain ⟨I,size,sub,_⟩ := h.retention x
  have a : count I ≤ degree (marked G) x := count_mono sub
  have := degree_split G x
  change k x < degree G x - bareDegree G x + 1
  omega

end Erdos151.Order67.LowerPrices
