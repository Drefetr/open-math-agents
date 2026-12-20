import order67_lean.pathrank.Main

/-! Isolate the unlabelled census from the mask and word tests.
The numbering works at any free root, even if its prescribed
neighbours have degrees below eight. -/
namespace Erdos151.Order67.PathRank
open Reduction Exterior41
open scoped Classical

variable {Q H : Host} {X : Set67} {v : V} {n : Nat}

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

def Listed (rows : List Nat) : Prop := ∃ g ∈ book, g.rows = rows

/-- No labels, path placements, excess or order of an ambient witness
enter this finite statement. -/
def Census : Prop :=
  ∀ n, 8 ≤ n → n ≤ 9 → ∀ L : Graph (Fin n), Shape L →
    ∃ rows, Listed rows ∧ Nonempty (Relabel L rows)

structure Frame (H : Host) (v : V) (rows : List Nat) where
  f : Fin rows.length → V
  inj : ∀ {i j}, f i = f j → i = j
  adj : ∀ i, H.adj v (f i)
  onto : ∀ y, H.adj v y → ∃ i, f i = y
  row : ∀ i j, (rows.get i).testBit j.val = true ↔ H.adj (f i) (f j)

theorem number (k : K4Free H) (st : R13.Strong H (H.adj v))
    (two : ∀ t, H.adj v t → ∃ i j, i ≠ j ∧ H.adj v i ∧ H.adj t i ∧ H.adj v j ∧ H.adj t j)
    (hi : degree H v ≤ 9) (census : Census) :
    ∃ rows, Listed rows ∧ Nonempty (Frame H v rows) := by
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
  obtain ⟨rows,h,⟨r⟩⟩ := census _ st.1 hi L shape
  refine ⟨rows,h,⟨⟨f ∘ r.idx,fun e => r.inj (inj e),fun i => adj _,?_,r.adj⟩⟩⟩
  intro t e
  obtain ⟨j,rfl⟩ := onto t e
  obtain ⟨i,rfl⟩ := r.onto j
  exact ⟨i,rfl⟩

private def pack (L : List (Fin n)) :=
  L.foldr (fun i a => (2^i.val : Nat) ||| a) 0

private theorem reads (L : List (Fin n)) (i : Fin n) :
    (pack L).testBit i.val = true ↔ i ∈ L := by
  induction L with
  | nil => simp [pack]
  | cons j js ih =>
    change ((2^j.val : Nat) ||| pack js).testBit i.val = true ↔ _
    rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    simp [Fin.ext_iff,eq_comm]

variable {rows : List Nat}

noncomputable def Frame.mask (a : Frame H v rows) (X : Set67) : Nat :=
  pack ((List.finRange rows.length).filter fun i => decide (X (a.f i) ∨ 9 ≤ degree H (a.f i)))

noncomputable def Frame.chart (a : Frame H v rows) (X : Set67) (paths masks : List Nat) :
    Chart H v ⟨rows,paths,masks⟩ (a.mask X) X :=
  ⟨a.f,a.inj,a.adj,a.onto,a.row,fun i => by simp [Frame.mask,reads]⟩

def MaskTest (H : Host) (X : Set67) : Prop :=
  ∀ v, Failure.free H X v → degree H v ≤ 9 → ∀ rows, Listed rows →
    ∀ a : Frame H v rows, ∃ p m, (⟨rows,p,m⟩ : Group) ∈ book ∧ a.mask X ∈ m

def WordTest (Q : Host) : Prop :=
  ∀ v, support Q v → degree Q v ≤ 9 → ∀ rows, Listed rows →
    ∀ a : Frame Q v rows, ∃ p m, (⟨rows,p,m⟩ : Group) ∈ book ∧
      a.mask (fun _ => False) ∈ m ∧ Projection (a.chart (fun _ => False) p m)

theorem MaskTest.raw (test : MaskTest H X) (census : Census)
    (crit : Failure.Critical H X) : RawCover H X := by
  intro v hv d
  obtain ⟨rows,h,⟨a⟩⟩ := number crit.four (v := v) ⟨crit.eight hv,crit.strong hv⟩
    (fun _ e => crit.two hv.2 e) d census
  obtain ⟨p,m,hg,hm⟩ := test v hv d rows h a
  exact ⟨_,hg,_,hm,⟨a.chart X p m⟩⟩

theorem WordTest.admission (test : WordTest Q) (census : Census)
    (k : K4Free Q) (m : Minimal Q) : SeedAdmission Q := by
  intro v hv d
  obtain ⟨rows,h,⟨a⟩⟩ := number k (R13.root_strong k m hv)
    (fun _ e => m.two_triangles e) d census
  obtain ⟨p,b,hg,hm,proj⟩ := test v hv d rows h a
  exact ⟨_,hg,_,hm,a.chart (fun _ => False) p b,proj⟩

/-- A more uniform sufficient route. These are local coverage obligations
with no numerical restriction on a containing witness. In contrast
Inputs allows all three tests to specialise to that witness. -/
structure LocalTables : Prop where
  census : Census
  words : ∀ Q, K4Free Q → Minimal Q → WordTest Q
  masks : ∀ H X, Failure.Critical H X → MaskTest H X
  tens : ∀ H X, Failure.Critical H X → TenFew H X
  pivots : ∀ H x y z, H.adj x y → H.adj y z → ¬ H.adj x z → x ≠ z →
    Failure.Critical H (pathSet x y z) → PivotCensus H x y z

theorem LocalTables.inputs (t : LocalTables) (k : K4Free Q) (m : Minimal Q) : Inputs Q where
  admission := (t.words Q k m).admission t.census k m
  placement := fun _ x y z H _ _ p crit => t.pivots H x y z p.xy p.yz p.xz p.path.ne crit
  prices := fun _ _ _ _ H _ _ _ crit _ _ =>
    ⟨(t.masks H _ crit).raw t.census crit,t.tens H _ crit⟩

theorem rankOfTables {G : Host} (k : K4Free G) (cap : Cap G) (tables : LocalTables) :
    Lower33.RankBound G :=
  rankBound k cap fun _ w _ _ _ => tables.inputs (k.mono (w.1.trans (marked_sub G))) w.2

#print axioms number
#print axioms MaskTest.raw
#print axioms WordTest.admission
end Erdos151.Order67.PathRank
