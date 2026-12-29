import Maximum

/-! Predicate counts under injections and restriction to an induced subgraph. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration weight weight_nil weight_cons)

variable {α β : Type} {d : Enumeration α} {t : Enumeration β}
  {Q : α → α → Prop} {K : β → β → Prop} {q n m : Nat}

open Classical in
private theorem weight_filter (S : α → Prop) (l : List α) :
    weight S l = (l.filter fun x => decide (S x)).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : S x <;> simp [h, ih, Nat.add_comm]

def image (f : β → α) (S : β → Prop) (x : α) : Prop := ∃ y, S y ∧ f y = x

/-- Even if f misses some labels, the image of each set has the same size. -/
theorem card_image (d : Enumeration α) (t : Enumeration β)
    {f : β → α} (inj : Function.Injective f) (S : β → Prop) :
    d.card (image f S) = t.card S := by
  classical
  let A := d.labels.filter fun x => decide (image f S x)
  let B := t.labels.filter fun y => decide (S y)
  have a : A.Nodup := List.Pairwise.filter _ d.nodup
  have b : (B.map f).Nodup :=
    List.Pairwise.map f (fun _ _ ne eq => ne (inj eq)) (List.Pairwise.filter _ t.nodup)
  have p : A.Perm (B.map f) := by
    apply (List.perm_ext_iff_of_nodup a b).mpr
    intro x
    simp [A, B, List.mem_map, d.covers, t.covers]
    rfl
  unfold Enumeration.card
  rw [weight_filter, weight_filter]
  exact p.length_eq.trans (List.length_map (f := f) (as := B))

theorem independent_image {f : β → α} (adj : ∀ x y, K x y ↔ Q (f x) (f y))
    (S : β → Prop) : Independent Q (image f S) ↔ Independent K S := by
  constructor
  · intro h x y sx sy xy
    exact h _ _ ⟨x, sx, rfl⟩ ⟨y, sy, rfl⟩ ((adj x y).mp xy)
  · rintro h _ _ ⟨x, sx, rfl⟩ ⟨y, sy, rfl⟩ xy
    exact h x y sx sy ((adj x y).mpr xy)

/-- Pull back a cap valid on the range of an embedding. -/
theorem induced_good (g : Host Q) (tf : TriangleFreeOn Q allV)
    {T : α → Prop} (cap : Capped Q d.card q T) (t : Enumeration β)
    {f : β → α} (inj : Function.Injective f) (into : ∀ x, T (f x))
    (adj : ∀ x y, K x y ↔ Q (f x) (f y)) : Good t q K := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact fun x y e => (adj y x).mpr (g.symm _ _ ((adj x y).mp e))
  · exact fun x e => g.irr _ ((adj x x).mp e)
  · intro x y z _ _ _ xy yz zx
    exact tf _ _ _ trivial trivial trivial ((adj x y).mp xy)
      ((adj y z).mp yz) ((adj z x).mp zx)
  · intro S _ ind
    rw [← card_image d t inj S]
    apply cap _ _ ((independent_image adj S).mpr ind)
    rintro _ ⟨x, _, rfl⟩
    exact into x

open Classical in
/-- The filtered labels enumerate the subtype, even when it is empty. -/
noncomputable def select (d : Enumeration α) (T : α → Prop) : Enumeration (Subtype T) := by
  let l := d.labels.filter fun x => decide (T x)
  have h : ∀ x, x ∈ l → T x := fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
  refine ⟨l.attachWith T h, ?_, ?_⟩
  · have eq : (l.attachWith T h).map Subtype.val = l :=
      (List.attachWith_map_val (f := id) h).trans (List.map_id l)
    apply List.Pairwise.of_map Subtype.val (S := Ne) (fun _ _ ne e => ne (congrArg _ e))
    rw [eq]
    exact List.Pairwise.filter _ d.nodup
  · intro x
    rw [List.mem_attachWith]
    exact List.mem_filter.mpr ⟨d.covers _, decide_eq_true x.property⟩

theorem select_card (d : Enumeration α) (T : α → Prop) :
    (select d T).card allV = d.card T := by
  have eq : image (@Subtype.val α T) allV = T := by
    funext x
    apply propext
    constructor
    · rintro ⟨y, _, rfl⟩
      exact y.property
    · exact fun h => ⟨⟨x, h⟩, trivial, rfl⟩
  rw [← card_image d _ (f := @Subtype.val α T) (fun _ _ => Subtype.ext) allV, eq]

theorem realized_subset (g : Host Q) (tf : TriangleFreeOn Q allV)
    {T : α → Prop} (cap : Capped Q d.card q T) : Realized q (d.card T) :=
  ⟨Subtype T, select d T, (fun x y => Q x.val y.val),
    induced_good g tf cap _ (f := Subtype.val) (fun _ _ => Subtype.ext)
      (fun x => x.property) (fun _ _ => Iff.rfl), select_card d T⟩

theorem trim (h : Realized q n) (le : m ≤ n) : Realized q m := by
  obtain ⟨α, d, Q, good, rfl⟩ := h
  obtain ⟨S, _, eq⟩ := Repair.extract_rank allV le
  rw [← eq]
  exact realized_subset good.1 good.2.1
    (fun I _ => good.2.2 I (fun _ _ => trivial))

end Erdos151.RamseyRelative.Gap
