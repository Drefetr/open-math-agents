import order67_lean.master.BusyTriangle35

/-! When at most one of the three uncovered outsiders has fewer than
two high neighbours, each pair has exactly one common anchor. Removing
that anchor would make room for the pair and any single at the anchor. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Busy35
open LowerPrices.Pure (zeros)
open scoped Classical
open private Pure.single Pure.bare_rev Pure.anchor from order67_lean.lowerprices.Pure
open private reached groups from order67_lean.master.BusyPoint35
open private zero_adj zero_pair triple card_pair pack from order67_lean.master.PureTwelve

variable {G : Host} {x a b c : V}

private theorem two_anchors (f : Facts G) (done : Complete G) (p : Spend35.Exterior G)
    (hx : Reduction.bareDegree G x = 12) (h3 : noContact G x = 3)
    (h7 : count (double35 G x) = 7) (v : V) (hv : zeros G x v)
    (many : 2 ≤ highBare G v) : count (fun i => Reduction.Bare G x i ∧ G.adj v i) ≤ 2 := by
  have pure (y) (hy : high G y) := p.pure y
    (fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hy)
  have xp := pure x (by unfold high; omega)
  have low (u : V) (z : zeros G x u) : ¬ high G u := by
    intro hu
    obtain ⟨y,a,b⟩ := done x u z.1.symm z.2.1
    exact z.2.2 ⟨y,Pure.anchor xp (G.symm a),Pure.bare_rev (Pure.anchor (pure u hu) (G.symm b))⟩
  let A := fun y => Reduction.Bare G v y ∧ high G y
  let R := reached G x v
  let Z := fun y => zeros G x y ∧ y ≠ v
  let T := fun y => Reduction.Bare G x y ∧ G.adj v y
  have z : noContact G x ≤ count Z + count (fun y => y = v) := by
    apply count_cover_le
    intro y h
    by_cases e : y = v
    · exact .inr e
    exact .inl ⟨h,e⟩
  rw [count_singleton] at z
  have occ : count (double35 G x) ≤ count R := groups f.cap hx hv

  have ar : highBare G v + count R ≤ count (fun y => A y ∨ R y) :=
    count_disjoint_le (fun _ h => .inl h) (fun _ h => .inr h) (by
      rintro y h ⟨_,_,_,s⟩
      exact s.1.2 h.2)
  have zt : count Z + count T ≤ count (fun y => Z y ∨ T y) :=
    count_disjoint_le (fun _ h => .inl h) (fun _ h => .inr h)
      (fun _ h t => h.1.2.1 t.1.1)
  have lim : count (fun y => A y ∨ R y) + count (fun y => Z y ∨ T y) ≤ degree G v := by
    refine count_disjoint_le (fun _ h => h.elim (fun a => a.1.1) (fun r => r.1))
      (fun _ h => h.elim (fun y => zero_adj f.cap hx hv y.1 y.2.symm) (fun t => t.2)) ?_
    rintro y (a|⟨_,j,hj,s⟩) (q|t)
    · exact low y q.1 a.2
    · exact hv.2.2 ⟨y,t.1,Pure.bare_rev a.1⟩
    · exact q.1.2.2 ⟨j,hj.1,Pure.bare_rev s.2.2.2⟩
    exact s.1.1.2 t.1.1
  have top := degree_le f.free f.cap v
  change count T ≤ 2
  omega

private theorem three_of {S : Set67} (u : S a) (v : S b) (w : S c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : 3 ≤ count S := by
  have t : count (fun i => i = a ∨ i = b) < count S := count_lt
    (by rintro _ (rfl|rfl) <;> assumption) w (fun h => h.elim ac.symm bc.symm)
  exact Nat.le_trans (Nat.succ_le_succ (card_pair _ _ ab)) t

private theorem unique_anchor (f : Facts G) (done : Complete G) (p : Spend35.Exterior G)
    (hx : Reduction.bareDegree G x = 12) (h3 : noContact G x = 3)
    (h7 : count (double35 G x) = 7) (ha : zeros G x a) (hb : zeros G x b)
    (hc : zeros G x c) (tri : Reduction.Tri G a b c) (many : 2 ≤ highBare G a)
    {y : V} (xy : Reduction.Bare G x y) (ya : G.adj y a) (yb : G.adj y b) :
    count (Pure.single G x y) = 0 := by
  have n : a ≠ b := fun h => G.loopless b (h ▸ tri.1)
  have ac : a ≠ c := fun h => G.loopless c (h ▸ tri.2.2)
  have other : ¬ ∃ i, Reduction.Bare G x i ∧ i ≠ y ∧ G.adj i a ∧ G.adj i b := by
    rintro ⟨i,t,ne,ia,ib⟩
    obtain ⟨_,j,jx,ja,jc⟩ := zero_pair f.cap hx ha hc ac
      (fun h => h.2 ⟨b,G.symm tri.1,tri.2.1⟩)
    have lim := two_anchors f done p hx h3 h7 a ha many
    have three := three_of (S := fun u => Reduction.Bare G x u ∧ G.adj a u) (a := i) (b := y) (c := j)
      ⟨t,G.symm ia⟩ ⟨xy,G.symm ya⟩ ⟨jx,G.symm ja⟩ ne
      (fun h => f.free i a b c ia ib (h.symm ▸ jc) tri)
      (fun h => f.free y a b c ya yb (h.symm ▸ jc) tri)
    exact Nat.not_succ_le_self 2 (Nat.le_trans three lim)
  have q := pack (T := fun i => i = a ∨ i = b) f.free f.cap hx xy
    (by rintro _ (rfl|rfl); exact ha; exact hb)
    (by rintro _ (rfl|rfl); exact ya; exact yb)
    (by
      rintro i hi ne _ _ (rfl|rfl) (rfl|rfl) t
      · exact G.loopless _ t.2.1
      · exact other ⟨i,hi,ne,t.1,G.symm t.2.2⟩
      · exact other ⟨i,hi,ne,G.symm t.2.2,t.1⟩
      · exact G.loopless _ t.2.1)
  change count (Pure.single G x y) + _ ≤ 2 at q
  have := Nat.le_trans (Nat.add_le_add_left (card_pair a b n) _) q
  omega

private theorem nonuser_pair (f : Facts G) (done : Complete G) (p : Spend35.Exterior G)
    (hx : Reduction.bareDegree G x = 12) (h3 : noContact G x = 3)
    (h7 : count (double35 G x) = 7) (sparse : count (sparse35 G 1) ≤ 1)
    (ha : zeros G x a) (hb : zeros G x b) (hc : zeros G x c) (tri : Reduction.Tri G a b c) :
    ∃ y, (Reduction.Bare G x y ∧ count (Pure.single G x y) = 0) ∧ G.adj y a ∧ G.adj y b := by
  have n : a ≠ b := fun h => G.loopless b (h ▸ tri.1)
  obtain ⟨_,y,xy,ya,yb⟩ := zero_pair f.cap hx ha hb n
    (fun h => h.2 ⟨c,tri.2.2,G.symm tri.2.1⟩)
  refine ⟨y,⟨xy,?_⟩,ya,yb⟩
  by_cases ea : 2 ≤ highBare G a
  · exact unique_anchor f done p hx h3 h7 ha hb hc tri ea xy ya yb
  by_cases eb : 2 ≤ highBare G b
  · have rev : Reduction.Tri G b a c := ⟨G.symm tri.1,G.symm tri.2.2,G.symm tri.2.1⟩
    exact unique_anchor f done p hx h3 h7 hb ha hc rev eb xy yb ya
  have mark : (Lower33.J G).adj a b := by rw [p.exactMarks]; exact tri.mark
  have u : 2 ≤ count (sparse35 G 1) := Nat.le_trans (card_pair a b n) (count_mono (by
    rintro _ (rfl|rfl)
    · exact ⟨mark.2.1,by omega⟩
    exact ⟨mark.2.2,by omega⟩))
  omega

theorem nonusers35 (f : Facts G) (done : Complete G) (p : Spend35.Exterior G)
    (hx : Reduction.bareDegree G x = 12) (h3 : noContact G x = 3)
    (h7 : count (double35 G x) = 7) (sparse : count (sparse35 G 1) ≤ 1) :
    3 ≤ count (fun y => Reduction.Bare G x y ∧ count (Pure.single G x y) = 0) := by
  obtain ⟨a,b,c,ha,hb,hc,n,m,l⟩ := triple (S := zeros G x) (Nat.le_of_eq h3.symm)
  have tri : Reduction.Tri G a b c :=
    ⟨zero_adj f.cap hx ha hb n,zero_adj f.cap hx hb hc l,zero_adj f.cap hx hc ha m.symm⟩
  obtain ⟨i,hi,ia,ib⟩ := nonuser_pair f done p hx h3 h7 sparse ha hb hc tri
  obtain ⟨j,hj,jb,jc⟩ := nonuser_pair f done p hx h3 h7 sparse hb hc ha tri.rotate
  obtain ⟨k,hk,kc,ka⟩ := nonuser_pair f done p hx h3 h7 sparse hc ha hb tri.rotate.rotate
  exact three_of hi hj hk
    (fun eq => f.free i a b c ia ib (eq.symm ▸ jc) tri)
    (fun eq => f.free i a b c ia ib (eq.symm ▸ kc) tri)
    (fun eq => f.free j a b c (eq.symm ▸ ka) jb jc tri)

#print axioms nonusers35
end Erdos151.Order67.Master
