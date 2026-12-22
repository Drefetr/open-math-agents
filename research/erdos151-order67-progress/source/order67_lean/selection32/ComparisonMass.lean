import order67_lean.selection32.Floors
import order67_lean.selection32.Range

/-! Keep all labels at the host and count each crossing once. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41 Lower33 Weighted27.Ramsey
open scoped Classical

def bareGraph (G : Host) : Host where
  adj := Bare G
  symm := fun h => ⟨G.symm h.1,fun ⟨t,a,b⟩ => h.2 ⟨t,b,a⟩⟩
  loopless := fun i h => G.loopless i h.1

theorem split_edges (F : Host) (P : Set67) :
    edges F = edges (cut F P) + edges (cut F (complement P)) + mass F P (complement P) := by
  have h : twice F = mass F P P + mass F (complement P) (complement P) +
      mass F P (complement P) + mass F (complement P) P := by
    unfold mass
    rw [← sum_degree,← total_add,← total_add,← total_add]
    apply total_congr
    intro v
    have := partition_degree F P v
    unfold complement at *
    by_cases p : P v <;> simp [p,keep] <;> omega
  rw [twice_edges,mass_edges,mass_edges,mass_symm F (complement P) P] at h
  omega

theorem remove_edges (F : Host) (x : V) :
    edges (cut F (remaining x)) = edges F - degree F x := by
  let P : Set67 := fun y => y = x
  have a : edges (cut F P) = 0 := by
    have no (i j : V) : ¬ (cut F P).adj i j := by
      rintro ⟨e,a,b⟩
      unfold P at a b
      subst i
      subst j
      exact F.loopless _ e
    rw [edge_total]
    simp [keep,no]
  have b : mass F P (complement P) = degree F x := by
    have eq : into F (complement P) x = degree F x :=
      Nat.le_antisymm (count_mono (fun _ h => h.2))
        (count_mono (fun _ h => ⟨fun e => F.loopless x (e ▸ h),h⟩))
    have id : mass F P (complement P) = total (fun y => keep (y=x) (degree F x : Int)) := by
      apply total_congr
      intro y
      by_cases e : y = x
      · subst y
        simp [P,eq]
      · simp [P,keep,e]
    rw [id,total_keep,count_singleton]
    simp
  have split := split_edges F P
  rw [a,b] at split
  change edges (cut F (complement P)) = _
  omega

theorem width_split (G : Host) :
    W G = 4 * edges (bareGraph G) + 2 * (edges (J G) + M G + crossings G) := by
  have a : W G = total (fun x => (degree (marked G) x : Int) +
      2*(degree (bareGraph G) x : Int)) := by
    apply total_congr
    intro x
    change (degree G x : Int) + bareDegree G x = _ + 2*(bareDegree G x : Int)
    have := degree_split G x
    omega
  rw [a,total_add,total_mul,sum_degree,sum_degree,twice_edges,twice_edges]
  have split : edges (marked G) = edges (J G) + M G + crossings G :=
    split_edges (marked G) (active G)
  omega

def inner (G : Host) (x : V) : Set67 := fun y => active G y ∧ remaining x y

theorem five_inner {G : Host} (k : K4Free G) (cap : Cap G) {x : V} (hx : fives G x) :
    edges (inherited G (inner G x)) = edges (J G) - 8 := by
  have eq : inherited G (inner G x) = cut (J G) (remaining x) :=
    Graph.ext (fun _ _ h => ⟨⟨h.1,h.2.1.1,h.2.2.1⟩,h.2.1.2,h.2.2.2⟩)
      (fun _ _ h => ⟨h.1.1,⟨h.1.2.1,h.2.1⟩,h.1.2.2,h.2.2⟩)
  rw [eq,remove_edges,(five_degrees k cap hx).2.2.1]
  rfl

theorem picked_complement (G : Host) (Y : Set67) (a : Paint) :
    picked G Y a + picked G Y (fun i j => !a i j) = edges (inherited G Y) := by
  unfold picked
  rw [edge_total,← total_add]
  apply total_congr
  intro i
  rw [← total_add]
  apply total_congr
  intro j
  cases e : a i j <;> simp [keep,e]

theorem flip_good {F : Host} {a : Paint} (h : Good F a) :
    Good F (fun i j => !a i j) := by
  refine ⟨fun x y => congrArg Bool.not (h.1 x y),?_⟩
  intro x y z xy yz zx eq
  exact h.2 x y z xy yz zx (by simpa using eq)

theorem choose_inner {G : Host} (k : K4Free G) (cap : Cap G) {x : V} (hx : fives G x)
    (del : Deletions G) (mode : Mode) (par : mode = .parity → exc (J G) = 18) :
    ∃ a : Paint, Good (inherited G (inner G x)) a ∧
      (mode = .parity → 2 * picked G (inner G x) a ≤ edges (J G) - 9) := by
  obtain ⟨a,h⟩ := del x hx.1 (inner G x) (fun p => p.2 rfl)
  by_cases p : mode = .parity
  · have eq := par p
    unfold exc at eq
    rw [twice_edges] at eq
    have pair := picked_complement G (inner G x) a
    rw [five_inner k cap hx] at pair
    by_cases low : 2 * picked G (inner G x) a ≤ edges (J G) - 9
    · exact ⟨a,h,fun _ => low⟩
    · exact ⟨_,flip_good h,fun _ => by omega⟩
  · exact ⟨a,h,fun h => (p h).elim⟩

variable {G : Host} {x : V} {f a b : Paint}

def maskGraph (G : Host) (x : V) (f : Paint)
    (ok : Good (inherited G (remaining x)) f) : Host where
  adj u v := (inherited G (remaining x)).adj u v ∧ f u v = true
  symm := fun h => ⟨(inherited G _).symm h.1, (ok.1 _ _).trans h.2⟩
  loopless := fun v h => (inherited G _).loopless v h.1

/-- Count the crossing marks selected in one copy at their active ends. -/
noncomputable def crossed (G : Host) (x : V) (f : Paint)
    (ok : Good (inherited G (remaining x)) f) :=
  mass (maskGraph G x f ok) (active G) (outside G)

def agrees (G : Host) (S : Set67) (f a : Paint) : Prop :=
  ∀ u v, (inherited G S).adj u v → f u v = a u v

theorem mask_inside (ok : Good (inherited G (remaining x)) f)
    (ha : agrees G (inner G x) f a) :
    edges (cut (maskGraph G x f ok) (active G)) = picked G (inner G x) a := by
  rw [edge_total]
  apply total_congr
  intro i
  apply total_congr
  intro j
  apply congrArg (fun p => keep p 1)
  apply propext
  constructor
  · rintro ⟨⟨⟨⟨m,ni,nj⟩,t⟩,ai,aj⟩,lt⟩
    have e : (inherited G (inner G x)).adj i j := ⟨m,⟨ai,ni⟩,aj,nj⟩
    exact ⟨e,(ha i j e).symm.trans t,lt⟩
  · rintro ⟨e,t,lt⟩
    exact ⟨⟨⟨⟨e.1,e.2.1.2,e.2.2.2⟩,(ha i j e).trans t⟩,e.2.1.1,e.2.2.1⟩,lt⟩

theorem mask_outside (hx : active G x) (ok : Good (inherited G (remaining x)) f)
    (hb : agrees G (outside G) f b) :
    edges (cut (maskGraph G x f ok) (outside G)) = picked G (outside G) b := by
  rw [edge_total]
  apply total_congr
  intro i
  apply total_congr
  intro j
  apply congrArg (fun p => keep p 1)
  apply propext
  constructor
  · rintro ⟨⟨⟨⟨m,_,_⟩,t⟩,oi,oj⟩,lt⟩
    have e : (inherited G (outside G)).adj i j := ⟨m,oi,oj⟩
    exact ⟨e,(hb i j e).symm.trans t,lt⟩
  · rintro ⟨e,t,lt⟩
    have ni : i ≠ x := fun eq => e.2.1 (eq.symm ▸ hx)
    have nj : j ≠ x := fun eq => e.2.2 (eq.symm ▸ hx)
    exact ⟨⟨⟨⟨e.1,ni,nj⟩,(hb i j e).trans t⟩,e.2.1,e.2.2⟩,lt⟩

theorem comparison_parts (ok : Good (inherited G (remaining x)) f) :
    edges (cut (comparison G (remaining x) f ok) (remaining x)) =
    edges (cut (bareGraph G) (remaining x)) + edges (maskGraph G x f ok) := by
  rw [edge_total,edge_total,edge_total,← total_add]
  apply total_congr
  intro u
  rw [← total_add]
  apply total_congr
  intro v
  have dis : Bare G u v → ¬ (marked G).adj u v := fun b m => b.2 m.2
  have eq : (cut (comparison G (remaining x) f ok) (remaining x)).adj u v ↔
      (cut (bareGraph G) (remaining x)).adj u v ∨ (maskGraph G x f ok).adj u v := by
    constructor
    · rintro ⟨⟨p,q,b|⟨m,h⟩⟩,_,_⟩
      · exact .inl ⟨b,p,q⟩
      · exact .inr ⟨⟨m,p,q⟩,h⟩
    · rintro (⟨b,p,q⟩|⟨⟨m,p,q⟩,h⟩)
      · exact ⟨⟨p,q,.inl b⟩,p,q⟩
      · exact ⟨⟨p,q,.inr ⟨m,h⟩⟩,p,q⟩
  by_cases b : (cut (bareGraph G) (remaining x)).adj u v
  · have n : ¬ (maskGraph G x f ok).adj u v := fun h => dis b.1 h.1.1
    simp [keep,eq,b,n]
  · simp [keep,eq,b]

theorem comparison_mass (hx : fives G x) (ok : Good (inherited G (remaining x)) f)
    (ha : agrees G (inner G x) f a) (hb : agrees G (outside G) f b) :
    edges (cut (comparison G (remaining x) f ok) (remaining x)) =
      edges (bareGraph G) - 5 + picked G (inner G x) a +
      picked G (outside G) b + crossed G x f ok := by
  have d : degree (bareGraph G) x = 5 := hx.2
  have h : edges (maskGraph G x f ok) =
      edges (cut (maskGraph G x f ok) (active G)) +
      edges (cut (maskGraph G x f ok) (outside G)) + crossed G x f ok :=
    split_edges _ _
  rw [comparison_parts,remove_edges,d,h,mask_inside ok ha,mask_outside hx.1 ok hb]
  omega

end Erdos151.Order67.Selection32
