import order67_lean.lowerprices.Cut
import order67_lean.comparisonfloors.Bridge

/-! Comparison inputs for the early prices. All comparison graphs and
degrees use the surviving labels. The floor hypotheses remain explicit. -/
namespace Erdos151.Order67.LowerPrices
open Reduction Exterior41
open scoped Classical

variable {G : Host}

theorem fee_eq : ComparisonFloors.smallFee = theta := by
  funext i
  unfold ComparisonFloors.smallFee theta
  split <;> simp_all

/-- The supplementary comparisons in mode 0 are needed at deletion
depths 1, 2 and 3 only. No assumption is made on the live union. -/
theorem weighted_three (h : ComparisonFloors.Nine) (g : ComparisonFloors.Elementary)
    (cap : Cap G) {P : Set67} {F : Host} (ok : ComparisonOK G P F) :
    (count P = 66 → 16698 + ComparisonFloors.bill F P theta ≤ 26 * mass F P P) ∧
    (count P = 65 → 15973 + ComparisonFloors.bill F P theta ≤ 26 * mass F P P) ∧
    (count P = 64 → 15308 + ComparisonFloors.bill F P theta ≤ 26 * mass F P P) := by
  rw [← fee_eq]
  exact ComparisonFloors.smallThree h g cap ok

theorem weighted66 (h : ComparisonFloors.Nine) (g : ComparisonFloors.Elementary)
    (cap : Cap G) : Weighted66 G :=
  fun _ _ ok => (weighted_three h g cap ok).1

/-- The unweighted T56 floors at j = 0,…,12, measured in edges. -/
def floors56 : List Nat := [335,322,308,295,281,268,255,242,230,219,208,195,185]

theorem floors56_valid (h : ComparisonFloors.Nine) (g : ComparisonFloors.Elementary)
    {j : Nat} (hi : j ≤ 12) :
    ComparisonFloors.Floor 13 (67-j) (ComparisonFloors.val floors56 j) := by
  have scan : (List.range 13).all (fun i =>
      decide (ComparisonFloors.val floors56 i ≤
        ComparisonFloors.val ComparisonFloors.weak13 (67-i))) = true := by decide +kernel
  exact ComparisonFloors.weaken (ComparisonFloors.validWeak13 h g (67-j))
    (of_decide_eq_true (List.all_eq_true.mp scan j (List.mem_range.mpr (by omega))))

theorem terminal56 (h : ComparisonFloors.Nine) (g : ComparisonFloors.Elementary)
    (cap : Cap G) {P : Set67} {R B : Host} (a : ComparisonOK G P R)
    (b : ComparisonOK G P B) {j : Nat} (hi : j ≤ 12) (sz : count P = 67-j) :
    4 * (ComparisonFloors.val floors56 j : Int) ≤ mass R P P + mass B P P := by
  have := floors56_valid h g hi R a.triangleFree P (ComparisonFloors.fromComparison cap a) sz
  have := floors56_valid h g hi B b.triangleFree P (ComparisonFloors.fromComparison cap b) sz
  omega

/-- One deletion removes two incidences for every incident edge. -/
theorem mass_delete (Q : Host) (x : V) :
    mass Q (deleted x) (deleted x) + 2 * (degree Q x : Int) = twice Q := by
  have single : Exterior41.total (fun v => keep (v = x) (degree Q x : Int)) =
      degree Q x := by rw [total_keep,count_singleton]; simp
  rw [← sum_degree]
  have eq : 2 * (degree Q x : Int) = Exterior41.total
      (fun v => keep (v = x) (degree Q x : Int) + keep (Q.adj x v) 1) := by
    rw [total_add,single,indicator,Int.two_mul]
    rfl
  rw [eq]
  unfold mass
  rw [← total_add]
  apply total_congr
  intro v
  by_cases h : v = x
  · subst v
    simp [keep,deleted,Q.loopless x]
  have degrees := partition_degree Q (deleted x) v
  by_cases e : Q.adj x v
  · have z : into Q (complement (deleted x)) v = 1 := by
      unfold into
      have seteq : (fun i => complement (deleted x) i ∧ Q.adj v i) = (fun i => i = x) := by
        funext i
        simp [complement,deleted]
        intro eq
        exact eq.symm ▸ Q.symm e
      rw [seteq,count_singleton]
    simp [keep,show deleted x v from h,h,e]
    omega
  · have z : into Q (complement (deleted x)) v = 0 := by
      apply count_empty
      intro i t
      have a : i = x := Classical.byContradiction t.1
      exact e (a ▸ Q.symm t.2)
    simp [keep,show deleted x v from h,h,e]
    omega

namespace Trim

def bare (G : Host) : Host where
  adj := Bare G
  symm := fun h => ⟨G.symm h.1,fun ⟨z,a,b⟩ => h.2 ⟨z,b,a⟩⟩
  loopless := fun _ h => G.loopless _ h.1

/-- D records retained marked edges. Every surviving triangle must
retain at least one edge of each colour. -/
structure Valid (G : Host) (P : Set67) (D : Host) (c : Paint) : Prop where
  sub : Sub D (marked G)
  sym : ∀ x y, c x y = c y x
  both : ∀ x y z, P x → P y → P z → Tri G x y z → ∀ b,
    (D.adj x y ∧ c x y = b) ∨ (D.adj y z ∧ c y z = b) ∨ (D.adj z x ∧ c z x = b)

variable {P : Set67} {D : Host} {c : Paint}

def side (h : Valid G P D c) (b : Bool) : Host where
  adj x y := Bare G x y ∨ D.adj x y ∧ c x y = b
  symm := fun {x y} a => a.imp (fun t => (bare G).symm t)
    (fun t => ⟨D.symm t.1,(h.sym y x).trans t.2⟩)
  loopless := fun x a => a.elim (fun t => G.loopless x t.1) (fun t => D.loopless x t.1)

theorem ok (h : Valid G P D c) (b : Bool) : ComparisonOK G P (cut (side h b) P) := by
  have sub : Sub (cut (side h b) P) G :=
    fun _ _ e => e.1.elim (fun t => t.1) (fun t => (h.sub t.1).1)
  have miss (x y : V) (e : (cut (side h b) P).adj x y) :
      ¬ (D.adj x y ∧ c x y = !b) := by
    rintro ⟨t,u⟩
    have v := (e.1.resolve_left (fun r => r.2 (h.sub t).2)).2
    cases b <;> simp_all only [Bool.not_true,Bool.not_false] <;> contradiction
  constructor
  · intro x y z t
    exact (h.both x y z t.1.2.1 t.2.1.2.1 t.2.2.2.1 (t.mono sub) (!b)).elim
      (miss x y t.1) (fun a => a.elim (miss y z t.2.1) (miss z x t.2.2))
  · intro S inc ind
    refine ⟨?_,fun x hx y hy e => ind x y hx hy ⟨.inl e,inc _ hx,inc _ hy⟩⟩
    intro x hx y hy z hz t
    have no (i j) (a : S i) (d : S j) : ¬ (D.adj i j ∧ c i j = b) :=
      fun e => ind i j a d ⟨.inr e,inc _ a,inc _ d⟩
    exact (h.both x y z (inc _ hx) (inc _ hy) (inc _ hz) t b).elim
      (no x y hx hy) (fun a => a.elim (no y z hy hz) (no z x hz hx))

theorem side_mass (h : Valid G P D c) :
    mass (cut (side h true) P) P P + mass (cut (side h false) P) P P =
      mass (bare G) P P + mass (bare G) P P + mass D P P := by
  unfold mass into
  simp only [← indicator,take_out,← total_add]
  refine total_congr fun x => total_congr fun y => ?_
  have dis (e : D.adj x y) : ¬ Bare G x y := fun t => t.2 (h.sub e).2
  by_cases a : P x
  · by_cases b : P y
    · by_cases e : D.adj x y
      · cases col : c x y <;> simp [cut,WitnessCore.restrict,side,bare,a,b,e,dis e,col,keep]
      · simp [cut,WitnessCore.restrict,side,bare,a,b,e,keep]
    · simp [b,keep]
  · simp [a,keep]

/-- Three times the saving required by the star and leaf terms. -/
noncomputable def saving (G : Host) (r : V → Nat) :=
  3 * (2 * twice (bare G) + twice (marked G)) - width3 G r

/-- Only the retained marked edges must be exhibited. Their deleted
incidences and the ambient crossing credit pay for the saving. -/
def Retention (G : Host) (r : V → Nat) : Prop :=
  ∀ x, active G x → Colourable (inherited G (deleted x)) →
    ∃ D c, Valid G (deleted x) D c ∧
      saving G r ≤ 3 * (mass (marked G) (deleted x) (deleted x) -
        mass D (deleted x) (deleted x)) + 6 * crossingAt G x

theorem pair66 {r : V → Nat} (ret : Retention G r) : Pair66 G r := by
  intro x hx good
  obtain ⟨D,c,v,paid⟩ := ret x hx good
  refine ⟨_,_,ok v true,ok v false,?_⟩
  rw [side_mass v]
  have bm := mass_delete (bare G) x
  have mm := mass_delete (marked G) x
  rw [show degree (bare G) x = bareDegree G x from rfl] at bm
  have := split_active hx
  unfold saving at paid
  unfold oneLoss
  omega

theorem untrimmed (good : Good (inherited G P) c) : Valid G P (marked G) c := by
  refine ⟨fun _ _ e => e,good.1,?_⟩
  intro x y z hx hy hz t b
  have no := good.2 x y z ⟨t.mark,hx,hy⟩ ⟨t.rotate.mark,hy,hz⟩
    ⟨t.rotate.rotate.mark,hz,hx⟩
  have bits : ∀ i j k d : Bool, ¬ (i = j ∧ j = k) → i = d ∨ j = d ∨ k = d :=
    by decide
  exact (bits _ _ _ b no).imp (fun e => ⟨t.mark,e⟩)
    (fun h => h.imp (fun e => ⟨t.rotate.mark,e⟩) (fun e => ⟨t.rotate.rotate.mark,e⟩))

theorem saving_eq (G : Host) (r : V → Nat) :
    saving G r = Exterior41.total (fun x =>
      let m := degree (marked G) x
      (if r x + 1 = m then 3 * ((m - 3 : Nat) : Int) else 0) +
      (if m = 2 then 2 else 0)) := by
  unfold saving width3
  rw [← sum_degree,← sum_degree,← total_mul,← total_add,← total_mul,← total_sub]
  apply total_congr
  intro x
  have part := degree_split G x
  have diff : degree G x - bareDegree G x = degree (marked G) x := by omega
  rw [show degree (bare G) x = bareDegree G x from rfl]
  simp only [width,diff]
  split <;> omega

/-- Only the vertices whose crossing credit fails to cover the saving
require any additional deletions from the marked graph. -/
theorem of_deficit {r : V → Nat} (trim : ∀ x, active G x →
    Colourable (inherited G (deleted x)) → 6 * (crossingAt G x : Int) < saving G r →
      ∃ D c, Valid G (deleted x) D c ∧
        saving G r ≤ 3 * (mass (marked G) (deleted x) (deleted x) -
          mass D (deleted x) (deleted x)) + 6 * crossingAt G x) : Pair66 G r := by
  apply pair66
  intro x hx good
  by_cases d : 6 * (crossingAt G x : Int) < saving G r
  · exact trim x hx good d
  obtain ⟨c,hc⟩ := good
  exact ⟨marked G,c,untrimmed hc,by omega⟩

end Trim
end Erdos151.Order67.LowerPrices
