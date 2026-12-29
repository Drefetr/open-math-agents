import Core72

/-! Exact distances for both signs. Two copies of chain72 per path joint
allow the requested polarity to be independent of the distance. -/

namespace Price58.R6

/-- A sender with an induced path of length d+2 whose first and last
edges are the signals. The level map rules out shortcuts in the whole
graph. The parameter same is true for agreement, false for opposition. -/
structure Separated71 (same : Bool) (d : ℕ) where
  V : Type
  [fin : Fintype V]
  [dec : DecidableEq V]
  H : Graph V
  four : Walk.FourFreeOn H Finset.univ
  path : Fin (d+3) → V
  inj : Function.Injective path
  induced : ∀ i j, H.adj (path i) (path j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val
  level : V → ℕ
  step : ∀ x y, H.adj x y → level y ≤ level x + 1
  height : ∀ i, level (path i) = i.val
  extend : ∀ a b : Bool, (a = b ↔ same = true) →
    ∃ s : Paint72 H, s.c (path 0) (path 1) = a ∧
      s.c (path ⟨d+1,by omega⟩) (path ⟨d+2,by omega⟩) = b
  forces : ∀ s : Paint72 H, s.c (path 0) (path 1) =
    s.c (path ⟨d+1,by omega⟩) (path ⟨d+2,by omega⟩) ↔ same = true

attribute [instance] Separated71.fin Separated71.dec

namespace Separated71
variable {same : Bool} {d : ℕ} (S : Separated71 same d)

/-- A prescription includes a symmetric good colouring of the same graph. -/
def Realises (a b : Bool) : Prop :=
  ∃ t : Paint72 S.H, t.c (S.path 0) (S.path 1) = a ∧
    t.c (S.path ⟨d+1,by omega⟩) (S.path ⟨d+2,by omega⟩) = b

theorem realises_iff (a b : Bool) : S.Realises a b ↔ (a = b ↔ same = true) := by
  refine ⟨?_,S.extend a b⟩
  rintro ⟨t,rfl,rfl⟩
  exact S.forces t

theorem signable : Walk.Signable S.H := by
  obtain ⟨s,_⟩ := S.extend true same (by cases same <;> decide)
  exact ⟨s.c,s.sym,s.good⟩

/-- The signals are distinct as unordered edges, including for d=0. -/
theorem signals :
    S.H.adj (S.path 0) (S.path 1) ∧
    S.H.adj (S.path ⟨d+1,by omega⟩) (S.path ⟨d+2,by omega⟩) ∧
    ¬ SamePair (S.path 0) (S.path 1) (S.path ⟨d+1,by omega⟩) (S.path ⟨d+2,by omega⟩) := by
  refine ⟨(S.induced _ _).mpr (.inl rfl),(S.induced _ _).mpr (.inl rfl),?_⟩
  rintro (⟨h,_⟩|⟨h,_⟩) <;> have e := congrArg Fin.val (S.inj h) <;>
    simp only [Fin.val_zero] at e <;> omega

/-- All walks between the two signal edges use at least d steps. -/
theorem distance (i j : Fin (d+3)) (hi : i.val < 2) (hj : d+1 ≤ j.val)
    (f : ℕ → S.V) (m : ℕ) (a : f 0 = S.path i) (b : f m = S.path j)
    (e : ∀ k < m, S.H.adj (f k) (f (k+1))) : d ≤ m := by
  have bound (k : ℕ) (hk : k ≤ m) : S.level (f k) ≤ S.level (f 0) + k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (S.step _ _ (e k hk)).trans (Nat.succ_le_succ (ih (by omega)))
  have h := bound m le_rfl
  rw [a,b,S.height,S.height] at h
  omega

/-- The subpath joining the inner endpoints attains the bound. -/
theorem attain :
    ∃ f : ℕ → S.V, f 0 = S.path 1 ∧ f d = S.path ⟨d+1,by omega⟩ ∧
      ∀ k < d, S.H.adj (f k) (f (k+1)) := by
  let ix (k : ℕ) : Fin (d+3) := ⟨min k d + 1,by omega⟩
  refine ⟨fun k => S.path (ix k),congrArg S.path ?_,congrArg S.path ?_,?_⟩
  · exact Fin.ext (by simp [ix])
  · exact Fin.ext (by simp [ix])
  · intro k hk
    exact (S.induced _ _).mpr (.inl (by dsimp [ix]; omega))

private def port (d : ℕ) (i : Fin 4) : Fin (d+3) :=
  ⟨if i.val < 2 then i.val else d + (i.val - 1),by split <;> omega⟩

/-- Reuse the same graph and signings wherever 72 needs a gap of four. -/
def toDistant72 (large : 4 ≤ d) : Distant72 same where
  V := S.V
  H := S.H
  four := S.four
  p i := S.path (port d i)
  inj := by
    intro i j h
    have e := congrArg Fin.val (S.inj h)
    simp only [port] at e
    split_ifs at e <;> omega
  first := S.signals.1
  second := S.signals.2.1
  level := S.level
  step := S.step
  gap i j hi hj := by
    rw [S.height,S.height]
    simp only [port,if_pos hi,if_neg (not_lt.mpr hj)]
    omega
  extend := S.extend
  forces := S.forces

end Separated71

open Finset Sum
noncomputable section

namespace ChainExtension71

/- The base is a path with d+2 edges and one isolated edge for each
consecutive pair of path edges. Glue a chain from each member of the pair
to its isolated edge. Their shared colour transmits the constraint. -/

private abbrev Base (d : ℕ) := Fin (d+3) ⊕ (Fin (d+1) × Bool)
private abbrev Index (d : ℕ) := Fin (d+1) × Bool

private def base (d : ℕ) : Graph (Base d) where
  adj
    | inl i, inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | inr (i,a), inr (j,b) => i = j ∧ a ≠ b
    | _, _ => False
  symm := by
    rintro (i|⟨i,a⟩) (j|⟨j,b⟩) e
    · exact e.symm
    · exact e
    · exact e
    · exact ⟨e.1.symm,e.2.symm⟩
  loop := by
    rintro (i|⟨i,a⟩)
    · omega
    · exact fun h => h.2 rfl

private theorem triangle_free (d : ℕ) : (base d).TriangleFree := by
  rintro (i|⟨i,a⟩) (j|⟨j,b⟩) (k|⟨k,c⟩) e f g
  all_goals first | exact e | exact f | skip
  · simp only [base] at e f g
    omega
  · exact (show ∀ a b c : Bool, a ≠ b → a ≠ c → b ≠ c → False by decide)
      a b c e.2 f.2 g.2

variable {d : ℕ}

private def edge (k : Index d) : Fin (d+2) :=
  if k.2 then k.1.succ else k.1.castSucc

private def pin (k : Index d) : Fin 4 → Base d
  | 0 => inl (edge k).castSucc
  | 1 => inl (edge k).succ
  | 2 => inr (k.1,false)
  | _ => inr (k.1,true)

private theorem split4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

private theorem injective (k : Index d) : Function.Injective (pin k) := by
  intro i j h
  have ne : (edge k).castSucc ≠ (edge k).succ := by
    intro e
    have h' := congrArg Fin.val e
    simp at h'
  rcases split4 i with rfl|rfl|rfl|rfl <;> rcases split4 j with rfl|rfl|rfl|rfl <;>
    first | rfl | exact False.elim (ne (inl.inj h)) | exact False.elim (ne (inl.inj h.symm)) |
      simp [pin] at h

private theorem induced (k : Index d) {s : Bool} (D : Distant72 s) (i j : Fin 4) :
    D.H.adj (D.p i) (D.p j) ↔ (base d).adj (pin k i) (pin k j) := by
  have e : (base d).adj (pin k 0) (pin k 1) := .inl rfl
  have a : (base d).adj (pin k 2) (pin k 3) := ⟨rfl,by decide⟩
  rcases split4 i with rfl|rfl|rfl|rfl <;> rcases split4 j with rfl|rfl|rfl|rfl
  all_goals first
    | exact iff_of_false (D.H.loop _) ((base d).loop _)
    | exact iff_of_true D.first e
    | exact iff_of_true D.second a
    | exact iff_of_true (D.H.symm D.first) ((base d).symm e)
    | exact iff_of_true (D.H.symm D.second) ((base d).symm a)
    | exact iff_of_false (D.no_cross _ _ (by decide) (by decide)) id
    | exact iff_of_false (fun h => D.no_cross _ _ (by decide) (by decide) (D.H.symm h)) id

/-- Only the constraint on the first path edge can be negative. -/
private def polarity (same : Bool) (k : Index d) : Bool :=
  if (edge k).val = 0 then same else true

variable (n : Negative72) (same : Bool)

private abbrev piece (k : Index d) := chain72 n (polarity same k)
private abbrev Fibre (k : Index d) := (piece n same k).V

private def glue (d : ℕ) :
    Glue72 (T := Fin 4) (base d) (fun k : Index d => Fibre n same k) where
  H k := (piece n same k).H
  l k := (piece n same k).p
  r := pin
  li k := (piece n same k).inj
  ri := injective
  induced k := induced k (piece n same k)

private abbrev Points (d : ℕ) :=
  Glue72.Space (Base d) (fun k : Index d => Fibre n same k)

private def level : Points n same d → ℕ
  | inl (inl x) => x.val
  | inl (inr (i,_)) => i.val + 1
  | inr ⟨k,_⟩ => k.1.val + 1

private theorem pin_bound (k : Index d) (i : Fin 4) :
    k.1.val ≤ level n same (inl (pin k i)) ∧
    level n same (inl (pin k i)) ≤ k.1.val + 2 := by
  rcases k with ⟨j,b⟩
  cases b <;> rcases split4 i with rfl|rfl|rfl|rfl <;> simp [level,pin,edge]
  omega

/-- Even a route through several pieces cannot save a step along the path. -/
private theorem step (x y : Points n same d) (e : (glue n same d).graph.adj x y) :
    level n same y ≤ level n same x + 1 := by
  let g := glue n same d
  have old (u v : Base d) (uv : (base d).adj u v) :
      level n same (inl v) ≤ level n same (inl u) + 1 := by
    rcases u with i|⟨i,a⟩ <;> rcases v with j|⟨j,b⟩
    · simp only [level,base] at uv ⊢
      omega
    · exact False.elim uv
    · exact False.elim uv
    · change j.val + 1 ≤ i.val + 1 + 1
      rw [uv.1]
      omega
  rcases g.edges e with ⟨u,v,rfl,rfl,uv⟩|⟨k,u,v,rfl,rfl,uv⟩
  · exact old u v uv
  rcases g.cases_emb k u with ⟨i,rfl⟩|hu <;> rcases g.cases_emb k v with ⟨j,rfl⟩|hv
  · rw [g.port,g.port]
    exact old _ _ ((g.induced k i j).mp uv)
  · rw [g.port,hv]
    exact Nat.add_le_add_right (pin_bound n same k i).1 1
  · rw [hu,g.port]
    exact (pin_bound n same k j).2
  · rw [hu,hv]
    exact Nat.le_succ _

/-- Prescribe a on the first path edge, b on every other edge of the base. -/
private def colour (a b : Bool) (x y : Base d) : Bool :=
  if x = inl 0 ∨ y = inl 0 then a else b

private theorem colour_sym (a b : Bool) (x y : Base d) : colour a b x y = colour a b y x := by
  simp only [colour,or_comm]

private def initial (d : ℕ) (a b : Bool) : Paint72 (base d) where
  c := colour a b
  sym := colour_sym a b
  good _ _ _ xy yz zx := False.elim (triangle_free d xy ((base d).symm zx) yz)

private theorem align (a b : Bool) (rel : a = b ↔ same = true) (k : Index d) :
    ∃ t : Paint72 ((glue n same d).H k), ∀ i j,
      ((glue n same d).H k).adj ((glue n same d).l k i) ((glue n same d).l k j) →
      t.c ((glue n same d).l k i) ((glue n same d).l k j) =
        colour a b (pin k i) (pin k j) := by
  let D := piece n same k
  have allowed : colour a b (pin k 0) (pin k 1) = colour a b (pin k 2) (pin k 3) ↔
      polarity same k = true := by
    have zero : (edge k).castSucc = 0 ↔ (edge k).val = 0 := Fin.ext_iff
    simp only [colour,pin,Sum.inl.injEq,zero,Fin.succ_ne_zero,or_false,Sum.inr_ne_inl,
      if_false,polarity]
    split
    · exact rel
    · simp
  obtain ⟨t,r,s⟩ := D.extend _ _ allowed
  refine ⟨t,?_⟩
  intro i j e
  change D.H.adj (D.p i) (D.p j) at e
  change t.c (D.p i) (D.p j) = _
  rcases split4 i with rfl|rfl|rfl|rfl <;> rcases split4 j with rfl|rfl|rfl|rfl
  all_goals first
    | exact False.elim (D.H.loop _ e)
    | exact r
    | exact s
    | exact (t.sym _ _).trans (r.trans (colour_sym _ _ _ _))
    | exact (t.sym _ _).trans (s.trans (colour_sym _ _ _ _))
    | exact False.elim (D.no_cross _ _ (by decide) (by decide) e)
    | exact False.elim (D.no_cross _ _ (by decide) (by decide) (D.H.symm e))

private def vertex (i : Fin (d+3)) : Points n same d := inl (inl i)

private theorem extend_end (d : ℕ) (a b : Bool) (rel : a = b ↔ same = true) :
    ∃ s : Paint72 (glue n same d).graph,
      s.c (vertex n same 0) (vertex n same 1) = a ∧
      s.c (vertex n same ⟨d+1,by omega⟩) (vertex n same ⟨d+2,by omega⟩) = b := by
  choose p hp using align (d := d) n same a b rel
  obtain ⟨s,h⟩ := (glue n same d).paint (initial d a b) p hp
  refine ⟨s,?_,?_⟩
  · unfold vertex
    rw [h]
    simp [initial,colour]
  · unfold vertex
    rw [h]
    simp [initial,colour,Fin.ext_iff]

/-- Read one constraint by restricting the given signing of the whole
graph to this very chain, including each of its signal edges. -/
private theorem read (s : Paint72 (glue n same d).graph) (k : Index d) :
    s.c (vertex n same (edge k).castSucc) (vertex n same (edge k).succ) =
      s.c (inl (inr (k.1,false))) (inl (inr (k.1,true))) ↔ polarity same k = true := by
  let g := glue n same d
  let t : Paint72 (g.H k) :=
    ⟨fun u v => s.c (g.emb k u) (g.emb k v),fun _ _ => s.sym _ _,
     fun _ _ _ a b c => s.good _ _ _
       ((g.part_iff k _ _).mpr a) ((g.part_iff k _ _).mpr b) ((g.part_iff k _ _).mpr c)⟩
  have h := (piece n same k).forces t
  change s.c (g.emb k (g.l k 0)) (g.emb k (g.l k 1)) =
    s.c (g.emb k (g.l k 2)) (g.emb k (g.l k 3)) ↔ _ at h
  rw [g.port,g.port,g.port,g.port] at h
  exact h

private theorem force_end (s : Paint72 (glue n same d).graph) :
    s.c (vertex n same 0) (vertex n same 1) =
      s.c (vertex n same ⟨d+1,by omega⟩) (vertex n same ⟨d+2,by omega⟩) ↔ same = true := by
  let col (j : Fin (d+2)) := s.c (vertex n same j.castSucc) (vertex n same j.succ)
  let aux (i : Fin (d+1)) := s.c (inl (inr (i,false))) (inl (inr (i,true)))
  have right (i : Fin (d+1)) : col i.succ = aux i :=
    (read n same s (i,true)).mpr (by simp [polarity,edge])
  have pair (i : Fin (d+1)) : col i.castSucc = col i.succ ↔
      (if i.val = 0 then same else true) = true := by
    rw [right]
    exact read n same s (i,false)
  have tailEq (i : ℕ) (hi : i ≤ d) : col ⟨i+1,by omega⟩ = col 1 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have next := (pair ⟨i+1,by omega⟩).mpr (by simp)
      exact next.symm.trans (ih (by omega))
  change col 0 = col ⟨d+1,by omega⟩ ↔ same = true
  rw [tailEq d le_rfl]
  exact pair 0

/-- Each call uses 72's chains grown from the same adjacent sender. -/
def build (d : ℕ) : Separated71 same d where
  V := Points n same d
  H := (glue n same d).graph
  four := (glue n same d).four
    (fun _ _ _ _ _ _ _ _ xy xz _ yz _ _ => triangle_free d xy xz yz)
    (fun k => (piece n same k).four)
  path := vertex n same
  inj := Sum.inl_injective.comp Sum.inl_injective
  induced i j := (glue n same d).base_iff (inl i) (inl j)
  level := level n same
  step := step n same
  height _ := rfl
  extend := extend_end n same d
  forces := force_end n same

end ChainExtension71

/-- A finite K₄-free sender at any exact signal distance, for either
polarity. The same graph works for both allowed assignments. -/
def separated71 (same : Bool) (d : ℕ) : Separated71 same d :=
  ChainExtension71.build (Classical.choice negative72_exists) same d

theorem separated_sender (same : Bool) (d : ℕ) : Nonempty (Separated71 same d) :=
  ⟨separated71 same d⟩

/-- Both equal prescriptions extend and no unequal prescription extends. -/
theorem positive_sender (d : ℕ) :
    ∃ S : Separated71 true d, ∀ a b, S.Realises a b ↔ a = b := by
  refine ⟨separated71 true d,fun a b => ?_⟩
  simp only [Separated71.realises_iff,iff_true]

/-- Both opposite prescriptions extend and no equal prescription extends. -/
theorem negative_sender (d : ℕ) :
    ∃ S : Separated71 false d, ∀ a b, S.Realises a b ↔ a ≠ b := by
  refine ⟨separated71 false d,fun a b => ?_⟩
  simp [Separated71.realises_iff]

/-- A drop-in witness for 72 with the requested minimum distance.
All four signal vertices are distinct even for small requests. -/
theorem distant_sender (same : Bool) (d : ℕ) :
    ∃ D : Distant72 same, ∀ i j : Fin 4, i.val < 2 → 2 ≤ j.val →
      ∀ (f : ℕ → D.V) (m : ℕ), f 0 = D.p i → f m = D.p j →
        (∀ k < m, D.H.adj (f k) (f (k+1))) → d ≤ m := by
  let S := separated71 same (max 4 d)
  refine ⟨S.toDistant72 (le_max_left _ _),?_⟩
  intro i j hi hj f m a b e
  apply (le_max_right 4 d).trans
  apply S.distance (Separated71.port _ i) (Separated71.port _ j) _ _ f m a b e
  · simpa only [Separated71.port,if_pos hi] using hi
  · simp only [Separated71.port,if_neg (not_lt.mpr hj)]
    omega

end
end Price58.R6
