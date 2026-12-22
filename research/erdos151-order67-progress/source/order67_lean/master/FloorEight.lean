import order67_lean.master.FloorPairCost

/-! The 80-edge case at order 30 and independence cap eight would
have a tight six with twelve two-step walks through sixes to other
sixes. Deletion at that six forces exactly ten such walks. -/
namespace Erdos151.Order67.Master.Sparse
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey
open scoped Classical
variable {F : Host} {P : Set67} {x : V} {s n m k : Nat} {r : List Nat} {a c : Int}

def exactLine (s n m k : Nat) (r : List Nat) (a c : Int) : Bool :=
  decide (a*(2*(m : Int)) + (n : Int)*c = 0) &&
    (List.range (s+2)).all fun i =>
      let f := (i : Int)*i - a*i - c + val r (n-1-i) - m
      decide (0 ≤ f ∧ (f = 0 → i = k ∨ i = k+1))

theorem tight_line (tf : TF F) (b : Bound F P (s+1))
    (sz : count P = n) (edge : mass F P P = 2*(m : Int))
    (old : Valid s r) (line : exactLine s n m k r a c = true) (hx : P x) :
    (into F P x = k ∨ into F P x = k+1) ∧
    mass F (link F P x) P = (into F P x : Int)*into F P x - a*into F P x - c := by
  simp only [exactLine,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at line
  have step (i) (hi : P i) : 0 ≤ fee F P a c i ∧ (fee F P a c i = 0 →
      (into F P i = k ∨ into F P i = k+1) ∧
        mass F (link F P i) P = (into F P i : Int)*into F P i - a*into F P i - c) := by
    have le := deg_upper tf b i
    have eq := line.2 (into F P i) (by omega)
    have := split_size hi F
    have child := old (n-1-into F P i) F tf _ (shrink b hi) (by omega)
    have := far_identity tf hi
    simp only [fee,keep,if_pos hi]
    omega
  have nn (i) : 0 ≤ fee F P a c i := by
    by_cases p : P i
    · exact (step _ p).1
    simp [fee,keep,p]
  have e : total (fee F P a c) = 0 := by
    unfold fee
    rw [total_sub,total_sub,total_sub,total_mul,total_keep,squares]
    change _ - a*mass F P P - _ - _ = _
    rw [sz,edge]
    have := line.1
    omega
  exact (step _ hx).2 (pointwise_zero nn e x)

theorem uniform23 (tf : TF F) (b : Bound F P 7)
    (sz : count P = 23) (edge : mass F P P = 92) (hx : P x) :
    into F P x = 4 := by
  have nz (i) : 0 ≤ keep (P i) 4 - keep (P i) (into F P i : Int) := by
    by_cases p : P i
    · have := (tight_line tf b sz (m := 46) edge validCore6
        (k := 3) (a := 1) (c := -4) (by decide +kernel) p).1
      simp only [keep,if_pos p]
      omega
    simp [keep,p]
  have q := pointwise_zero nz (by
    rw [total_sub,total_keep]
    change (count P : Int)*4 - mass F P P = 0
    rw [sz,edge];rfl) x
  simp only [keep,if_pos hx] at q
  omega

def sixes (F : Host) (P : Set67) (x : V) : Prop := P x ∧ into F P x = 6

theorem rigid30 (tf : TF F) (b : Bound F P 8)
    (sz : count P = 30) (edge : mass F P P = 160) (hx : P x) :
    (into F P x = 5 ∧ mass F (link F P x) P = 26) ∨
    (into F P x = 6 ∧ mass F (link F P x) P = 34) := by
  obtain ⟨u,t⟩ := tight_line tf b sz (m := 80) edge validCore7
    (k := 5) (a := 3) (c := -16) (by decide +kernel) hx
  rcases u with d|d <;> rw [d] at t <;> omega

theorem mass30 (tf : TF F) (b : Bound F P 8)
    (sz : count P = 30) (edge : mass F P P = 160) (A : Set67) (sub : ∀ i, A i → P i) :
    mass F A P = (count A : Int)*5 + (count (fun i => A i ∧ sixes F P i) : Int) := by
  unfold mass
  rw [←total_keep,←indicator,←total_add]
  apply total_congr
  intro i
  by_cases g : A i
  · have p := sub i g
    rcases rigid30 tf b sz edge p with ⟨d,_⟩|⟨d,_⟩ <;> simp [keep,sixes,g,p,d]
  simp [keep,g]

theorem six_count (tf : TF F) (b : Bound F P 8)
    (sz : count P = 30) (edge : mass F P P = 160) : count (sixes F P) = 10 := by
  have id := mass30 tf b sz edge P (fun _ a => a)
  have eq : (fun i => P i ∧ sixes F P i) = sixes F P :=
    funext fun _ => propext ⟨And.right,fun t => ⟨t.1,t⟩⟩
  rw [edge,sz,eq] at id
  omega

theorem six_link (tf : TF F) (b : Bound F P 8)
    (sz : count P = 30) (edge : mass F P P = 160) (hx : P x) :
    (into F (sixes F P) x : Int) = 3*(into F P x : Int) - 14 := by
  have id := mass30 tf b sz edge (link F P x) (fun _ a => a.1)
  have eq : (fun i => link F P x i ∧ sixes F P i) =
      (fun i => sixes F P i ∧ F.adj x i) :=
    funext fun _ => propext ⟨fun t => ⟨t.2,t.1.2⟩,fun t => ⟨⟨t.1.1,t.2⟩,t.1⟩⟩
  rw [eq] at id
  change _ = (into F P x : Int)*5 + into F (sixes F P) x at id
  have := rigid30 tf b sz edge hx
  omega

theorem walks30 (tf : TF F) (b : Bound F P 8)
    (sz : count P = 30) (edge : mass F P P = 160) (hx : sixes F P x) : False := by
  let L := link F P x
  let H := sixes F P
  have a : count L = 6 := hx.2
  have d : into F P x = 6 := hx.2
  have e : mass F L P = 34 := ((rigid30 tf b sz edge hx.1).resolve_left
    (fun u => by omega)).2
  have lhs : mass F L H = 3 * mass F L P - (count L : Int)*14 := by
    unfold mass
    rw [←total_keep,←total_mul,←total_sub]
    apply total_congr
    intro i
    by_cases u : L i
    · simp only [keep,if_pos u]
      exact six_link tf b sz edge u.1
    simp [keep,u]
  have common (i) (p : H i) (ne : i ≠ x) (no : ¬ F.adj x i) : into F L i = 2 := by
    have f : far F P x i := ⟨p.1,ne,no⟩
    have u := split_size hx.1 F
    have q := far_identity tf hx.1
    change _ = _ + 2 * mass F L P at q
    have := uniform23 tf (shrink b hx.1) (by omega) (by omega) f
    have := far_degree f
    have := p.2
    unfold L
    omega
  have rhs : mass F H L =
      (count H : Int)*2 + (count (fun i => i = x) : Int)*4 -
        (count (fun i => H i ∧ F.adj x i) : Int)*2 := by
    unfold mass
    rw [←total_keep,←total_keep,←total_keep,←total_add,←total_sub]
    apply total_congr
    intro i
    by_cases eq : i = x
    · subst i
      have q : H x := hx
      have dx : into F L x = 6 :=
        Eq.trans (Nat.le_antisymm (count_mono fun _ t => t.1)
          (count_mono fun _ t => ⟨t,t.2⟩)) a
      simp [keep,q,F.loopless,dx]
    by_cases p : H i
    · by_cases t : F.adj x i
      · have no : into F L i = 0 := count_empty fun j g =>
          tf x i j ⟨t,g.2,F.symm g.1.2⟩
        simp [keep,p,t,eq,no]
      simp [keep,p,t,eq,common i p eq t]
    simp [keep,p,eq]
  rw [count_singleton,show count H = 10 from six_count tf b sz edge] at rhs
  change mass F H L = _ - (into F H x : Int)*2 at rhs
  have size : (into F H x : Int) = 4 := by
    have v := six_link tf b sz edge hx.1
    unfold H; omega
  rw [size,mass_symm] at rhs
  omega

theorem floor8_30 : Floor 8 30 81 := by
  intro F tf P b sz
  apply Classical.byContradiction
  intro no
  have lo := validCore8 30 F tf P b sz
  change 2*(80 : Int) ≤ mass F P P at lo
  have := mass_edges F P
  have edge : mass F P P = 160 := by omega
  obtain ⟨i,hi⟩ := member (P := sixes F P) (by rw [six_count tf b sz edge];decide)
  exact walks30 tf b sz edge hi

end Erdos151.Order67.Master.Sparse
