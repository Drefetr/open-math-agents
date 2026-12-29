import Balanced

/-! Two extra vertices over the merge of 59. The left input has an
independent set D away from the matched labels and exposed ends.
Its deletion lowers the cap by one. -/
namespace Erdos151.RamseyRelative.Gap.Return92
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration)
open Erdos151.RamseyRelative.Four

variable {p q n m k : Nat}

structure Drop (A : Block (p+1) n k) (D : A.V → Prop) : Prop where
  independent : Independent A.K D
  clear : ∀ i, ¬ D (A.x i)
  ends : ∀ b, Apart D (A.U b)
  base : ∀ I, Independent A.K I → Apart I D → A.d.card I ≤ p
  step : ∀ I, Independent A.K I → Apart I D → ∀ b, Apart I (A.U b) → A.d.card I + 1 ≤ p

variable (A : Block (p+1) n k) (B : Block q m k) (W : Witness B) (D : A.V → Prop)

abbrev Core := field A.K B.K A.x B.x
abbrev Body := graph (Core A B) link (mergeRow A B W)

/-- Besides D, the two new vertices see ce and Cdf respectively. -/
def extra : Bool → Sum (FloorV A B) Port → Prop
  | _, .inl (.inl (.inl x)) => D x
  | b, .inl (.inl (.inr y)) => b = true ∧ B.U false y
  | _, .inl (.inr _) => False
  | false, .inr s => s = .c ∨ s = .e
  | true, .inr s => s = .d ∨ s = .f

theorem extra_ind (h : Drop A D) (b : Bool) :
    Independent (Body A B W) (extra A B D b) := by
  apply (independent_iff _).mpr
  refine ⟨?_, (independent_iff _).mpr ⟨fun _ _ _ _ e => e,
    (independent_iff _).mpr ⟨?_, h.independent, ?_⟩, fun _ e => False.elim e⟩, ?_⟩
  · cases b <;> rintro _ _ (rfl|rfl) (rfl|rfl) <;> decide
  · exact fun x y hx hy => (triangle_iff.mp B.good.2.1).2.2.1 false x y hx.2 hy.2
  · rintro _ _ _ dx ⟨i,rfl,rfl⟩
    exact h.clear i dx
  · have sep := (triangle_iff.mp B.good.2.1).2.2.2 false true (by decide)
    have free (v : B.V) (x : A.V) (dx : D x) : ¬ redirect A B v x := by
      rintro ⟨i,rfl,_⟩
      exact h.clear i dx
    cases b <;> rintro _ (rfl|rfl) ((x|y)|i) hx row
    · exact free W.w x hx row
    · exact Bool.false_ne_true hx.1
    · exact hx
    · exact h.ends false x hx row
    · exact Bool.false_ne_true hx.1
    · exact hx
    · exact free W.z x hx row
    · exact sep y hx.2 row
    · exact hx
    · exact h.ends true x hx row
    · exact sep y hx.2 row
    · exact hx

private theorem restore (b : Bool) {J : B.V → Prop} (hj : Independent B.K J)
    (miss : Apart J (B.U b)) : B.d.card J + 1 ≤ q := by
  have v := cap_iff.mp B.good.2.2 (fun i => i = b) J
    (by rintro _ _ rfl rfl; exact fun ne => ne rfl) hj (by rintro _ rfl; exact miss)
  have size : ends.card (fun i => i = b) = 1 := by
    cases b <;> simp [ends, Enumeration.card]
  rwa [size] at v

private theorem recover {J : B.V → Prop} {z : B.V} (hz : ∃ i, B.U i z)
    (hj : Independent B.K J) (mc : Apart J (B.U false)) (md : Apart J (B.U true))
    (mz : Apart J (outer B.K B.U z)) : B.d.card J + 2 ≤ q := by
  obtain ⟨i, iz⟩ := hz
  have miss (b : Bool) : Apart J (B.U b) := by cases b; exact mc; exact md
  have g := (graph_host_iff.mp B.good.1).1
  have plus := ind_insert g.symm z (g.irr z) hj
    (fun x hx e => mz x hx ⟨e, mc x hx, md x hx⟩)
  have ok : Apart (DegreeThree.Insert z J) (B.U (!i)) := by
    rintro x (rfl|hx)
    · exact (triangle_iff.mp B.good.2.1).2.2.2 i (!i) (by cases i <;> decide) _ iz
    · exact miss _ x hx
  have v := restore B _ plus ok
  rw [B.d.counts z J (fun h => miss i z h iz)] at v
  exact v

-- The refill and redirect argument here follows 59's merge_bound.
-- Keep the actual filled sets so we can use the two extra rows.
private theorem account (h : Drop A D) (T : Bool → Prop) (S : Port → Prop) (U : FloorV A B → Prop)
    (someSite : ∃ b, T b)
    (miss : ∀ b, T b → Apart (Sum.elim U S) (extra A B D b))
    (s : Independent link S) (u : Independent (field A.K B.K A.x B.x) U)
    (away : ∀ i, S i → Apart U (mergeRow A B W i)) :
    (floorEnum A B).card U + sites.card S + ends.card T ≤ p+q+1 := by
  have gp := (graph_host_iff.mp A.good.1).1
  have gq := (graph_host_iff.mp B.good.1).1
  obtain ⟨I, J, hi, hj, size, first, second⟩ :=
    refill A.d B.d (indices k) gp gq A.inj B.inj A.ind B.ind u
  have left (t : Port) (b : Bool) (eq : leftRow A B W t = A.U b)
      (st : S t) : Apart I (A.U b) := by
    intro a ia ua
    rcases first a ia with old|⟨i, rfl⟩
    · rw [← eq] at ua
      exact away t st (.inl (.inl a)) old ua
    · exact A.free i b ua
  have right (t : Port) (b : Bool) (eq : rows B.K B.U W.z W.w t = B.U b)
      (st : S t) : Apart J (B.U b) := by
    intro y jy uy
    rcases second y jy with old|⟨i, rfl, _⟩
    · rw [← eq] at uy
      exact away t st (.inl (.inr y)) old uy
    · exact B.free i b uy
  -- A right mate added during refill had its left mate already selected.
  -- The redirected row excludes exactly those partners that could spoil
  -- the outer miss required for a three-site selection.
  have keep (t r : Port) (v : B.V)
      (eq : rows B.K B.U W.z W.w t = outer B.K B.U v)
      (redirected : leftRow A B W r = redirect A B v)
      (st : S t) (sr : S r) : Apart J (outer B.K B.U v) := by
    intro y jy hit
    rcases second y jy with old|⟨i, rfl, used⟩
    · rw [← eq] at hit
      exact away t st (.inl (.inr y)) old hit
    · have h : leftRow A B W r (A.x i) := by
        rw [redirected]
        exact ⟨i, rfl, hit⟩
      exact away r sr (.inl (.inl (A.x i))) used h

  have offD : Apart I D := by
    obtain ⟨b,tb⟩ := someSite
    intro x ix dx
    rcases first x ix with old|⟨i,rfl⟩
    · exact miss b tb (.inl (.inl (.inl x))) old (by cases b <;> exact dx)
    · exact h.clear i dx
  have ip := h.base I hi offD
  have jq := cap_iff.mp B.good.2.2 (fun _ => False) J (by rintro _ _ h'; contradiction) hj
    (by rintro _ h'; contradiction)
  rw [card_empty] at jq
  have ab : S .a ∨ S .b → A.d.card I + 1 ≤ p := by
    rintro (a|b)
    · exact h.step I hi offD false (left .a false rfl a)
    · exact h.step I hi offD true (left .b true rfl b)
  have cd : S .c ∨ S .d → B.d.card J + 1 ≤ q := by
    rintro (c|d)
    · exact restore B false hj (right .c false rfl c)
    · exact restore B true hj (right .d true rfl d)
  have ef : S .e ∨ S .f → A.d.card I + 1 ≤ p ∧ B.d.card J + 1 ≤ q := by
    rintro (e|f)
    · exact ⟨h.step I hi offD false (left .e false rfl e), restore B false hj (right .e false rfl e)⟩
    · exact ⟨h.step I hi offD true (left .f true rfl f), restore B true hj (right .f true rfl f)⟩
  unfold floorEnum
  rw [← size]
  have card : sites.card S = tag S .a + (tag S .b + (tag S .c + (tag S .d +
      (tag S .e + (tag S .f + 0))))) := rfl
  have charge (x y : Port) (xy : link x y) :
      tag S x + tag S y ≤ 1 ∧ (tag S x + tag S y ≠ 0 → S x ∨ S y) := by
    by_cases hx : S x
    · simp [tag, hx, (show ¬ S y from fun hy => s x y hx hy xy)]
    · by_cases hy : S y <;> simp [tag, hx, hy]
  obtain ⟨aa,fa⟩ := charge .a .b rfl
  obtain ⟨cc,fc⟩ := charge .c .d rfl
  obtain ⟨ee,fe⟩ := charge .e .f rfl
  by_cases two : T false ∧ T true
  · have et : ends.card T = 2 := by simp [Enumeration.card, ends, two.1, two.2]
    have c : ¬ S .c := fun h' => miss false two.1 (.inr .c) h' (.inl rfl)
    have d : ¬ S .d := fun h' => miss true two.2 (.inr .d) h' (.inl rfl)
    have e : ¬ S .e := fun h' => miss false two.1 (.inr .e) h' (.inr rfl)
    have f : ¬ S .f := fun h' => miss true two.2 (.inr .f) h' (.inr rfl)
    have plus := restore B false hj (by
      intro y jy uy
      rcases second y jy with old|⟨i,rfl,_⟩
      · exact miss true two.2 (.inl (.inl (.inr y))) old ⟨rfl,uy⟩
      · exact B.free i false uy)
    have c0 : tag S .c + tag S .d = 0 := by simp [tag,c,d]
    have e0 : tag S .e + tag S .f = 0 := by simp [tag,e,f]
    by_cases a : tag S .a + tag S .b = 0
    · omega
    · have := ab (fa a)
      omega
  have et : ends.card T ≤ 1 := by
    by_cases x : T false
    · simp [Enumeration.card, ends, x, (show ¬ T true from fun y => two ⟨x,y⟩)]
    · by_cases y : T true <;> simp [Enumeration.card, ends, x, y]
  by_cases last : tag S .e + tag S .f = 0
  · have l : A.d.card I + (tag S .a + tag S .b) ≤ p := by
      by_cases a : tag S .a + tag S .b = 0
      · omega
      · have := ab (fa a)
        omega
    by_cases c : tag S .c + tag S .d = 0
    · omega
    · have := cd (fc c)
      omega
  obtain ⟨one, one'⟩ := ef (fe last)
  by_cases small : sites.card S ≤ 2
  · omega
  have firstPair := fa (by omega)
  have secondPair := fc (by omega)
  have double : B.d.card J + 2 ≤ q := by
    rcases firstPair with a|b
    · have e := (fe last).resolve_right (fun f => s .a .f a f rfl)
      have d := secondPair.resolve_left (fun c => s .a .c a c rfl)
      exact recover B W.hz hj (right .e false rfl e) (right .d true rfl d)
        (keep .a .d W.z rfl rfl a d)
    · have f := (fe last).resolve_left (fun e => s .b .e b e rfl)
      have c := secondPair.resolve_right (fun d => s .b .d b d rfl)
      exact recover B W.hw hj (right .c false rfl c) (right .f true rfl f)
        (keep .b .c W.w rfl rfl b c)
  omega

theorem return_good (h : Drop A D) :
    Good (((floorEnum A B).sum sites).sum ends) (p+q+1)
      (graph (Body A B W) (fun _ _ => False) (extra A B D)) := by
  have g := merge_good A B W
  refine ⟨graph_host g.1 ⟨fun _ _ e => e, fun _ e => e⟩,
    triangle_iff.mpr ⟨g.2.1, fun _ _ _ _ _ _ e => False.elim e,
      extra_ind A B W D h, fun _ _ e => False.elim e⟩, cap_iff.mpr ?_⟩
  intro T V _ hv avoid
  by_cases hs : ∃ b, T b
  · obtain ⟨s,u,away⟩ := (independent_iff _).mp hv
    rw [Enumeration.card_sum]
    refine account A B W D h _ _ _ hs ?_ s u away
    rintro b tb (x|i)
    · exact avoid b tb (.inl x)
    · exact avoid b tb (.inr i)
  · have zero := ends.mono T (fun _ => False) (fun b tb => hs ⟨b,tb⟩)
    rw [card_empty] at zero
    have := g.2.2 V (fun _ _ => trivial) hv
    omega

include B W in
theorem return_merge (h : Drop A D) : Realized (p+q+1) (n+m+k+4) := by
  refine ⟨_, _, _, return_good A B W D h, ?_⟩
  rw [Enumeration.card_sum]
  change ((floorEnum A B).sum sites).card allV + ends.card allV = _
  rw [merge_order, card_labels ends]
  rfl

end Erdos151.RamseyRelative.Gap.Return92
