import Compare109

/-! A surplus label pays at least five more marks in a minimum-marked
comparison. Use the cycle on five colours at each induced deletion. -/
namespace Erdos151.Restore109
open Erdos151.Return78
open Erdos151.RamseyRelative.Direct (Enumeration)
open Erdos151.RamseyRelative.Triple (allV)
open Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.Components (BothRows)
open Erdos151.RamseyRelative.DegreeThree (Insert Inside)

variable {V : Type} {G : Graph V} {d : Enumeration V} {C : Nat}

private theorem flip {a b : V} (ab : MarkedIn G allV a b) : MarkedIn G allV b a := by
  obtain ⟨e, t, h, at', bt⟩ := ab
  exact ⟨G.symm e, t, h, bt, at'⟩

def FiveAt (G : Graph V) (x : V) : Prop :=
  ∃ f : Fin 5 → V, Function.Injective f ∧ ∀ i, MarkedIn G allV x (f i)

private theorem greedy (low : ∀ x, ¬ FiveAt G x) (l : List V) :
    ∃ r : V → Fin 5, ∀ a ∈ l, ∀ b ∈ l, MarkedIn G allV a b → r a ≠ r b := by
  classical
  induction l with
  | nil => exact ⟨fun _ => 0, by simp⟩
  | cons x l ih =>
    obtain ⟨r, ok⟩ := ih
    have free : ∃ i : Fin 5, ∀ y, MarkedIn G allV x y → i ≠ r y := by
      apply Classical.byContradiction
      intro no
      have every (i : Fin 5) : ∃ y, MarkedIn G allV x y ∧ i = r y := by
        apply Classical.byContradiction
        intro miss
        exact no ⟨i, fun y e eq => miss ⟨y, e, eq⟩⟩
      let f := fun i => Classical.choose (every i)
      have yes (i) : MarkedIn G allV x (f i) ∧ i = r (f i) := Classical.choose_spec (every i)
      exact low x ⟨f, fun i j eq => (yes i).2.trans ((congrArg r eq).trans (yes j).2.symm),
        fun i => (yes i).1⟩
    obtain ⟨i, avoid⟩ := free
    refine ⟨fun y => if y = x then i else r y, ?_⟩
    intro a ha b hb e
    by_cases ax : a = x
    · subst a
      have bx : b ≠ x := fun eq => G.loopless x (eq ▸ e.1)
      simpa [bx] using avoid b e
    by_cases bx : b = x
    · subst b
      simpa [ax] using Ne.symm (avoid a (flip e))
    simp only [if_neg ax, if_neg bx]
    exact ok a ((List.mem_cons.mp ha).resolve_left ax) b
      ((List.mem_cons.mp hb).resolve_left bx) e

private abbrev cycle (i j : Fin 5) :=
  (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val

/-- Any proper five-colouring of the marked edges gives a comparison
by retaining the bare edges and the marked edges crossing a cycle edge. -/
theorem five_colour (c : Cap G d C) (r : V → Fin 5)
    (ok : ∀ x y, MarkedIn G allV x y → r x ≠ r y) : d.card allV ≤ M C := by
  have red : ∀ i j k, cycle i j → cycle i k → ¬ cycle j k := by decide +kernel
  have blue : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ¬ cycle i j → ¬ cycle i k → cycle j k := by decide +kernel
  let H := fun x y => G.adj x y ∧ (MarkedIn G allV x y → cycle (r x) (r y))
  have split {a b t} (tri : Triangle G a b t) :
      MarkedIn G allV a b ∧ MarkedIn G allV a t ∧ MarkedIn G allV b t := by
    obtain ⟨ab, at', bt⟩ := tri
    exact ⟨⟨ab,t,trivial,at',bt⟩, ⟨at',b,trivial,ab,G.symm bt⟩,
      ⟨bt,a,trivial,G.symm ab,G.symm at'⟩⟩
  apply (maximum C).2
  refine ⟨V, d, H, ⟨⟨?_, fun x xx => G.loopless x xx.1⟩, ?_, ?_⟩, rfl⟩
  · exact fun x y h => ⟨G.symm h.1, fun m => Or.symm (h.2 (flip m))⟩
  · intro a b t _ _ _ ab bt ta
    obtain ⟨m, n, p⟩ := split (a := a) (b := b) (t := t) ⟨ab.1, G.symm ta.1, bt.1⟩
    exact red _ _ _ (ab.2 m) (Or.symm (ta.2 (flip n))) (bt.2 p)
  · intro A _ ind
    apply c
    refine ⟨fun _ _ => trivial, ?_, ?_⟩
    · intro a b ha hb ab
      exact Classical.byContradiction fun no => ind a b ha hb ⟨ab, fun m => (no m).elim⟩
    · intro a b t ha hb ht tri
      obtain ⟨m, n, p⟩ := split tri
      exact ind b t hb ht ⟨p.1, fun _ => blue _ _ _ (ok _ _ m) (ok _ _ n) (ok _ _ p)
        (fun edge => ind a b ha hb ⟨m.1, fun _ => edge⟩)
        (fun edge => ind a t ha ht ⟨n.1, fun _ => edge⟩)⟩

theorem five_neighbours (c : Cap G d C) (large : M C < d.card allV) : ∃ x, FiveAt G x := by
  apply Classical.byContradiction
  intro no
  obtain ⟨r, ok⟩ := greedy (G := G) (fun x h => no ⟨x,h⟩) d.labels
  exact Nat.not_le_of_lt large (five_colour c r (fun x y => ok x (d.covers x) y (d.covers y)))

private def gone (G : Graph V) (a : V) (z : V × V) :=
  Mark G z ∧ ¬ (z.1 ≠ a ∧ z.2 ≠ a ∧ MarkedIn G (· ≠ a) z.1 z.2)

private theorem cost_five (d : Enumeration V) {x : V} (h : FiveAt G x) :
    10 ≤ (prodEnum d d).card (gone G x) := by
  obtain ⟨f, inj, edge⟩ := h
  let a := fun i => (x, f i)
  let b := fun i => (f i, x)
  let U := image a allV
  let W := image b allV
  have off : ∀ z, U z → ¬ W z := by
    rintro _ ⟨i, _, rfl⟩ ⟨j, _, eq⟩
    have same : f j = x := congrArg Prod.fst eq
    exact G.loopless x (same ▸ (edge j).1)
  have sub : Inside (BothRows U W) (gone G x) := by
    rintro _ (⟨i, _, rfl⟩|⟨i, _, rfl⟩)
    · exact ⟨edge i, fun m => m.1 rfl⟩
    · exact ⟨flip (edge i), fun m => m.2.1 rfl⟩
  have ct := (prodEnum d d).mono _ _ sub
  have ai : Function.Injective a := fun _ _ eq => inj (congrArg Prod.snd eq)
  have bi : Function.Injective b := fun _ _ eq => inj (congrArg Prod.fst eq)
  rw [card_union _ off] at ct
  unfold U W at ct
  rw [card_image _ (indices 5) ai, card_image _ (indices 5) bi, card_indices] at ct
  exact ct

/-- The induced graph on the other vertices loses both orientations
of every deleted mark, including marks with no surviving witness. -/
private theorem erase (k : K4Free G) (c : Cap G d C)
    (a : V) (tenGone : 10 ≤ (prodEnum d d).card (gone G a)) :
    ∃ (W : Type) (H : Graph W) (w : Enumeration W),
    K4Free H ∧ Cap H w C ∧ w.card allV + 1 = d.card allV ∧ mu H w + 5 ≤ mu G d := by
  let T := fun x => x ≠ a
  let w := select d T
  let v := @Subtype.val V T
  let H := induce G v
  have inj : Function.Injective v := fun _ _ => Subtype.ext
  obtain ⟨free, small, _⟩ := induced_bounds k c w inj
  refine ⟨_, H, w, free, small, ?_, ?_⟩
  · have full : Insert a T = allV := funext fun x =>
      propext (iff_of_true (Classical.em (x = a)) trivial)
    have count := d.counts a T (fun h => h rfl)
    rw [full] at count
    exact (congrArg Nat.succ (select_card d T)).trans count.symm
  · let map := fun p : Subtype T × Subtype T => (v p.1, v p.2)
    let K := image map (Mark H)
    have mi : Function.Injective map := fun _ _ eq =>
      Prod.ext (inj (congrArg Prod.fst eq)) (inj (congrArg Prod.snd eq))
    have ok : ∀ z, K z → T z.1 ∧ T z.2 ∧ MarkedIn G T z.1 z.2 := by
      rintro _ ⟨⟨x,y⟩, ⟨xy,t,_,xt,yt⟩,rfl⟩
      exact ⟨x.property, y.property, xy, t.val, t.property, xt, yt⟩
    have sub : Inside (BothRows K (gone G a)) (Mark G) := by
      rintro z (h|h)
      · obtain ⟨_, _, xy,t,_,xt,yt⟩ := ok z h
        exact ⟨xy,t,trivial,xt,yt⟩
      · exact h.1
    have ct := (prodEnum d d).mono _ _ sub
    rw [card_union _ (A := K) (B := gone G a) (fun z m n => n.2 (ok z m))] at ct
    unfold K at ct
    rw [card_image _ (prodEnum w w) mi] at ct
    change marks H w + _ ≤ marks G d at ct
    rw [marks_twice, marks_twice] at ct
    omega

/-- Pay five unordered marks for each surplus vertex, without a
secondary optimization. Each restriction is tested intrinsically. -/
theorem trim_credit (k : K4Free G) (c : Cap G d C) (s : Nat)
    (size : d.card allV = M C + 1 + s) :
    ∃ (W : Type) (H : Graph W) (w : Enumeration W),
      K4Free H ∧ Cap H w C ∧ w.card allV = M C + 1 ∧ mu H w + 5*s ≤ mu G d := by
  induction s generalizing V with
  | zero => exact ⟨_, G, d, k, c, size, Nat.le_refl _⟩
  | succ s ih =>
    obtain ⟨x, hi⟩ := five_neighbours c (by omega)
    have tenGone := cost_five d hi
    obtain ⟨W, H, w, free, small, count, credit⟩ := erase k c x tenGone
    obtain ⟨U, J, u, free', small', count', credit'⟩ := ih free small (by omega)
    exact ⟨U, J, u, free', small', count', by omega⟩

namespace Rows
variable {I S : Type} {R : V → Prop} {F : Sites I S}
  {e : Enumeration I} {f : Enumeration S} {h g : Nat}

theorem surplus_test (D : Rows G R I) (p : Profile F e f h g)
    (k : K4Free G) (ord : d.card allV = M C + 1)
    (c : CapIn G d R (C-h)) (hc : h ≤ C) (mn : Minimum G d C)
    (cost : loss d R + d.card D.X ≤ g) :
    D.lost d + 5 * (g - (loss d R + d.card D.X)) ≤ h * D.sigma d e := by
  have size := D.order d p
  have split := card_comp d R
  have new := D.cap p c
  rw [Nat.sub_add_cancel hc] at new
  unfold loss at cost ⊢
  obtain ⟨W, H, w, free, small, n, fewer⟩ := trim_credit (D.k4 F k) new
    (g - (d.card (fun x => ¬ R x) + d.card D.X)) (by omega)
  have lower := mn H w free small (n.trans ord.symm)
  have eq := D.mark_identity d p
  omega

/-- The two-rank obstruction on the same four roots at loss nine. -/
theorem nine_tradeoff (D : Rows G R (Fin 4)) (k : K4Free G)
    (ord : d.card allV = M C + 1) (hc : 2 ≤ C) (c : CapIn G d R (C-2))
    (mn : Minimum G d C) (nine : loss d R = 9) (small : d.card D.X ≤ 3) :
    D.lost d + 5 * (3 - d.card D.X) ≤ 2 * D.sigma d (indices 4) := by
  have test := D.surplus_test fourProfile k ord c hc mn (by omega)
  omega

#check five_colour
#print axioms five_colour
#check five_neighbours
#print axioms five_neighbours
#check trim_credit
#print axioms trim_credit
#check surplus_test
#print axioms surplus_test
#check nine_tradeoff
#print axioms nine_tradeoff
end Rows
end Erdos151.Restore109
