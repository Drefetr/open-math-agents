import order67_lean.lowerdensity.PriceData

/-! Separate the unlabelled ten-link census from the light-position
exclusions, adapting the graph numbering from PathRank.Numbering. -/
namespace Erdos151.Order67.LowerDensity.Ten
open Reduction Exterior41 PathRank
open scoped Classical

variable {Q H : Host} {v : V} {n : Nat}

private noncomputable def members (S : Fin n → Prop) :=
  (List.finRange n).filter fun i => decide (S i)

private theorem mem_members (S : Fin n → Prop) (i : Fin n) : i ∈ members S ↔ S i := by
  simp [members]

private theorem members_nodup (S : Fin n → Prop) : (members S).Nodup :=
  (List.nodup_finRange n).sublist List.filter_sublist

structure Shape (L : Graph (Fin n)) : Prop where
  triangle : ∀ i j k, ¬ Tri L i j k
  minimum : ∀ i, 2 ≤ degree L i
  maximum : ∀ i, degree L i + 4 ≤ n
  cut : ¬ WitnessCore.Split L (fun _ => True)

structure Relabel (L : Graph (Fin n)) (rows : List Nat) where
  idx : Fin rows.length → Fin n
  inj : ∀ {i j}, idx i = idx j → i = j
  onto : ∀ j, ∃ i, idx i = j
  adj : ∀ i j, (rows.get i).testBit j.val = true ↔ L.adj (idx i) (idx j)

/-- No labels, prices or global graph order occur in this enumeration. -/
def Census : Prop :=
  ∀ n, n = 10 → ∀ L : Graph (Fin n), Shape L →
    ∃ c ∈ cases10, Nonempty (Relabel L c.rows)

structure Frame (H : Host) (v : V) (rows : List Nat) where
  f : Fin rows.length → V
  inj : ∀ {i j}, f i = f j → i = j
  adj : ∀ i, H.adj v (f i)
  onto : ∀ y, H.adj v y → ∃ i, f i = y
  row : ∀ i j, (rows.get i).testBit j.val = true ↔ H.adj (f i) (f j)

theorem numberBase {α : Type} (rows : α → List Nat) (cases : List α) (k : K4Free H) (st : R13.Strong H (H.adj v))
    (two : ∀ t, H.adj v t → ∃ i j, i ≠ j ∧ H.adj v i ∧ H.adj t i ∧ H.adj v j ∧ H.adj t j)
    (census : ∀ L : Graph (Fin (degree H v)), Shape L →
      ∃ c ∈ cases, Nonempty (Relabel L (rows c))) :
    ∃ c ∈ cases, Nonempty (Frame H v (rows c)) := by
  let f : Fin (degree H v) → V := (members (H.adj v)).get
  have inj {i j} (h : f i = f j) : i = j :=
    Fin.ext ((List.getElem_inj (members_nodup (H.adj v))).mp h)
  have adj (i) : H.adj v (f i) := (mem_members _ _).mp ((members _).get_mem i)
  have onto (t) (e : H.adj v t) : ∃ i, f i = t :=
    List.mem_iff_get.mp ((mem_members _ _).mpr e)
  let L : Graph (Fin (degree H v)) :=
    ⟨fun i j => H.adj (f i) (f j),fun e => H.symm e,fun i => H.loopless (f i)⟩
  have size (i) : degree L i = count (fun t => H.adj v t ∧ H.adj (f i) t) := by
    let A := members (L.adj i)
    let B := members (fun t => H.adj v t ∧ H.adj (f i) t)
    have per : (A.map f).Perm B := by
      apply (List.perm_ext_iff_of_nodup
        ((members_nodup _).map f (fun _ _ ne h => ne (inj h))) (members_nodup _)).mpr
      intro t
      simp only [List.mem_map,mem_members]
      constructor
      · rintro ⟨j,e,rfl⟩
        exact ⟨adj j,e⟩
      · rintro ⟨e,d⟩
        obtain ⟨j,rfl⟩ := onto t e
        exact ⟨j,d,rfl⟩
    have h := per.length_eq
    rw [List.length_map] at h
    exact h
  have shape : Shape L := by
    refine ⟨fun i j l t => k v _ _ _ (adj i) (adj j) (adj l) t,?_,?_,?_⟩
    · intro i
      rw [size]
      obtain ⟨a,b,ne,va,ia,vb,ib⟩ := two _ (adj i)
      have lt := count_lt (S := fun u => u = a) (T := fun u => H.adj v u ∧ H.adj (f i) u)
        (fun _ e => e.symm ▸ And.intro va ia) ⟨vb,ib⟩ (Ne.symm ne)
      rw [count_singleton] at lt
      exact lt
    · intro i
      rw [size]
      exact st.codegree k (adj i)
    rintro ⟨b,ok⟩
    let c := fun y => decide (∃ i, f i = y ∧ b i = true)
    have rd (i) : c (f i) = b i := by
      rw [Bool.eq_iff_iff]
      exact decide_eq_true_iff.trans ⟨fun ⟨_,e,h⟩ => inj e ▸ h,fun h => ⟨i,rfl,h⟩⟩
    apply st.2
    refine ⟨c,?_⟩
    intro i j l t vi vj ij a vl vt lt d
    obtain ⟨i,rfl⟩ := onto _ vi
    obtain ⟨j,rfl⟩ := onto _ vj
    obtain ⟨l,rfl⟩ := onto _ vl
    obtain ⟨t,rfl⟩ := onto _ vt
    rw [rd,rd] at a d
    rcases ok (x := i) (y := j) (z := l) (w := t) trivial trivial ij a trivial trivial lt d
      with ⟨e,g⟩|⟨e,g⟩
    · exact .inl ⟨congrArg f e,congrArg f g⟩
    · exact .inr ⟨congrArg f e,congrArg f g⟩
  obtain ⟨c,h,⟨r⟩⟩ := census L shape
  refine ⟨c,h,⟨⟨f ∘ r.idx,fun e => r.inj (inj e),fun i => adj _,?_,r.adj⟩⟩⟩
  intro t e
  obtain ⟨j,rfl⟩ := onto t e
  obtain ⟨i,rfl⟩ := r.onto j
  exact ⟨i,rfl⟩

theorem number (k : K4Free H) (st : R13.Strong H (H.adj v))
    (two : ∀ t, H.adj v t → ∃ i j, i ≠ j ∧ H.adj v i ∧ H.adj t i ∧ H.adj v j ∧ H.adj t j)
    (d : degree H v = 10) (census : Census) :
    ∃ c ∈ cases10, Nonempty (Frame H v c.rows) :=
  numberBase Case.rows cases10 k st two (census _ d)

def pack (L : List (Fin n)) :=
  L.foldr (fun i a => (2^i.val : Nat) ||| a) 0

theorem reads (L : List (Fin n)) (i : Fin n) :
    (pack L).testBit i.val = true ↔ i ∈ L := by
  induction L with
  | nil => simp [pack]
  | cons j js ih =>
    change ((2^j.val : Nat) ||| pack js).testBit i.val = true ↔ _
    rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    simp [Fin.ext_iff,eq_comm]

/-- Each designated pair, triple or larger set must contain a heavy
position. The singletons follow from the codegree bound alone. -/
def Screens (Q : Host) : Prop :=
  ∀ v, degree Q v = 10 → ∀ c ∈ cases10, ∀ a : Frame Q v c.rows,
    ∀ s ∈ c.clauses, 2 ≤ s.length →
      ∃ i : Fin c.rows.length, i.val ∈ s ∧ 9 ≤ degree Q (a.f i)

private theorem forced_hit {c : Case} {s : List Nat} (k : K4Free Q) (m : Minimal Q)
    (a : Chart Q v c.group n) (yes : c.forced s = true) : ∃ i ∈ s, n.testBit i = true := by
  obtain ⟨i,_,hit⟩ := List.any_eq_true.mp yes
  obtain ⟨hi,big⟩ := of_decide_eq_true hit
  refine ⟨i.val,hi,(a.heavy i).mpr ?_⟩
  have e := Q.symm (a.adj i)
  have small := (R13.root_strong k m (show support Q (a.f i) from ⟨_,e⟩)).codegree k e
  have eq : bits c.rows.length (c.rows.get i) = count (fun t => Q.adj (a.f i) t ∧ Q.adj v t) := by
    have p := (a.codegree i).trans (joint_swap Q v (a.f i) (fun _ => True))
    simp only [joint,and_true] at p
    exact p
  rw [eq] at big
  omega

theorem tenTest (k : K4Free Q) (m : Minimal Q) (c : Census) (s : Screens Q) : TenTest Q := by
  intro v d _
  have lo : MinEight Q := fun _ h => WitnessCore.minimum_degree k m h
  have hv : support Q v := WitnessCore.support_iff_degree_pos.mpr (by omega)
  obtain ⟨r,hr,⟨a⟩⟩ := number k (R13.root_strong k m hv)
    (fun _ e => m.two_triangles e) d c
  let mask := pack ((List.finRange r.rows.length).filter fun i => decide (9 ≤ degree Q (a.f i)))
  let chart : Chart Q v r.group mask :=
    ⟨a.f,a.inj,a.adj,a.onto,a.row,fun i => by
      change mask.testBit i.val = true ↔ False ∨ _
      unfold mask
      rw [reads _ (show Fin r.rows.length from i), List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => .inr h.2,fun h => ⟨List.mem_finRange _,h.resolve_left id⟩⟩⟩
  have ok := List.all_eq_true.mp checked r hr
  apply score_lt chart lo d ok
  intro t ht
  rw [Case.check,Bool.and_eq_true] at ok
  have test := List.all_eq_true.mp ok.2 t ht
  rw [Bool.or_eq_true] at test
  rcases test with long|force
  · obtain ⟨i,hi,large⟩ := s v d r hr a t ht (of_decide_eq_true long)
    exact ⟨i.val,hi,(chart.heavy i).mpr large⟩
  exact forced_hit k m chart force

end Erdos151.Order67.LowerDensity.Ten
