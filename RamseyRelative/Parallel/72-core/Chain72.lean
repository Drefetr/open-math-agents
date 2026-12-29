import Glue72

/-!
Each path edge shares a negative constraint with its successor. Internal
vertices of constraint i have level i+1, while the path itself uses the
natural numbering. No edge moves more than one level.
-/
namespace Price58.R6
open Finset Sum

namespace Chain72

private def path (N : ℕ) : Graph (Fin (N+2)) where
  adj j k := j.val + 1 = k.val ∨ k.val + 1 = j.val
  symm e := e.symm
  loop j := by omega

private theorem noTri (N : ℕ) : (path N).TriangleFree := by
  intro j k l
  simp only [path]
  omega

private def alt (b : Bool) (j : ℕ) : Bool := if j % 2 = 0 then b else !b

private theorem alt_succ (b : Bool) (j : ℕ) : alt b (j+1) = !alt b j := by
  unfold alt
  split_ifs <;> first | rfl | exact (Bool.not_not _).symm | omega

private def paint {N : ℕ} (b : Bool) (j k : Fin (N+2)) : Bool :=
  alt b (min j.val k.val)

private theorem paint_sym {N : ℕ} (b : Bool) (j k : Fin (N+2)) :
    paint b j k = paint b k j := by simp only [paint,min_comm]

private def pin {N : ℕ} (i : Fin N) (a : Fin 3) : Fin (N+2) :=
  ⟨i.val + a.val, by omega⟩

private theorem pin_inj {N : ℕ} (i : Fin N) : Function.Injective (pin i) := by
  intro a b h
  have h' := congrArg Fin.val h
  simp only [pin] at h'
  omega

private def tip {N : ℕ} (large : 6 ≤ N) (a : Fin 4) : Fin (N+2) :=
  ⟨if a.val < 2 then a.val else N + a.val - 2, by split <;> omega⟩

private theorem tip_inj {N : ℕ} (large : 6 ≤ N) : Function.Injective (tip large) := by
  intro a b h
  have h' := congrArg Fin.val h
  simp only [tip] at h'
  split_ifs at h' <;> omega

/-- A path constraint is one negation. Recover every edge colour inductively. -/
private theorem parity {N : ℕ} (large : 6 ≤ N)
    (c : Fin (N+2) → Fin (N+2) → Bool)
    (step : ∀ i : Fin N, c (pin i 0) (pin i 1) ≠ c (pin i 1) (pin i 2)) :
    c (tip large 2) (tip large 3) = alt (c (tip large 0) (tip large 1)) N := by
  let b := c (tip large 0) (tip large 1)
  have walk (j : ℕ) (le : j ≤ N) :
      c ⟨j,by omega⟩ ⟨j+1,by omega⟩ = alt b j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have ne := step ⟨j,le⟩
      change c ⟨j,_⟩ ⟨j+1,_⟩ ≠ c ⟨j+1,_⟩ ⟨j+2,_⟩ at ne
      rw [alt_succ, ← ih (by omega)]
      exact (show ∀ p q : Bool, p ≠ q → q = !p by decide) _ _ ne
  exact walk N (le_refl N)

private theorem paint_pin {N : ℕ} (b : Bool) (i : Fin N) :
    paint b (pin i 0) (pin i 1) = alt b i.val ∧
    paint b (pin i 1) (pin i 2) = !alt b i.val := by
  simp only [paint,pin,Fin.val_zero,Fin.val_one, Nat.add_zero]
  change alt b (min i.val (i.val+1)) = _ ∧ alt b (min (i.val+1) (i.val+2)) = _
  rw [min_eq_left (by omega : i.val ≤ i.val + 1),
    min_eq_left (by omega : i.val+1 ≤ i.val+2),alt_succ]
  exact ⟨rfl,rfl⟩

private theorem pin_edges {N : ℕ} (i : Fin N) (a d : Fin 3) :
    (path N).adj (pin i a) (pin i d) ↔
      SamePair a d 0 1 ∨ SamePair a d 1 2 := by
  simp only [path, pin, SamePair]
  omega

private theorem triple (n : Negative72) (a d : Fin 3) :
    n.H.adj (n.p a) (n.p d) ↔ SamePair a d 0 1 ∨ SamePair a d 1 2 := by
  constructor
  · intro h
    have t : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases t a with rfl|rfl|rfl <;> rcases t d with rfl|rfl|rfl <;>
      first
      | exact False.elim (n.H.loop _ h)
      | exact False.elim (n.tips h)
      | exact False.elim (n.tips (n.H.symm h))
      | unfold SamePair; decide
  · rintro ((⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩))
    · exact n.first
    · exact n.H.symm n.first
    · exact n.second
    · exact n.H.symm n.second

private def pieces (n : Negative72) (N : ℕ) :
    Glue72 (T := Fin 3) (path N) (fun _ : Fin N => n.V) where
  H _ := n.H
  l _ := n.p
  r := pin
  li _ := n.inj
  ri := pin_inj
  induced i a d := (triple n a d).trans (pin_edges i a d).symm

private def invert {X : Type} {G : Graph X} (s : Paint72 G) : Paint72 G where
  c x y := !s.c x y
  sym _ _ := congrArg Bool.not (s.sym _ _)
  good x y z e f g h := s.good x y z e f g ⟨Bool.not_inj h.1,Bool.not_inj h.2⟩

private theorem orient (n : Negative72) (b : Bool) :
    ∃ s : Paint72 n.H, s.c (n.p 0) (n.p 1) = b ∧ s.c (n.p 1) (n.p 2) = !b := by
  have ex : ∃ s : Paint72 n.H, s.c (n.p 0) (n.p 1) = b := by
    by_cases eq : n.start.c (n.p 0) (n.p 1) = b
    · exact ⟨n.start,eq⟩
    · exact ⟨invert n.start,(show ∀ p q : Bool, p ≠ q → (!p) = q by decide) _ _ eq⟩
  obtain ⟨s,rfl⟩ := ex
  exact ⟨s,rfl,(show ∀ p q : Bool, p ≠ q → q = !p by decide) _ _ (n.forces s)⟩

private def basePaint {N : ℕ} (b : Bool) : Paint72 (path N) where
  c := paint b
  sym := paint_sym b
  good _ _ _ e f g := False.elim (noTri N e ((path N).symm g) f)

private theorem align (n : Negative72) {N : ℕ} (b : Bool) (i : Fin N) :
    ∃ s : Paint72 n.H, ∀ a d, n.H.adj (n.p a) (n.p d) →
      s.c (n.p a) (n.p d) = paint b (pin i a) (pin i d) := by
  obtain ⟨s,l,r⟩ := orient n (alt b i.val)
  obtain ⟨p,q⟩ := paint_pin b i
  refine ⟨s,?_⟩
  intro a d e
  rcases (triple n a d).mp e with ((⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩))
  · exact l.trans p.symm
  · rw [s.sym,paint_sym]
    exact l.trans p.symm
  · exact r.trans q.symm
  · rw [s.sym,paint_sym]
    exact r.trans q.symm

private abbrev Points (n : Negative72) (N : ℕ) :=
  Glue72.Space (Fin (N+2)) (fun _ : Fin N => n.V)

private def level {n : Negative72} {N : ℕ} : Points n N → ℕ
  | inl j => j.val
  | inr ⟨i,_⟩ => i.val + 1

private theorem height_gap {n : Negative72} {N : ℕ} (large : 6 ≤ N)
    (i j : Fin 4) (ih : i.val < 2) (jh : 2 ≤ j.val) :
    level (n := n) (inl (tip large i)) + 4 ≤ level (n := n) (inl (tip large j)) := by
  simp only [level,tip,if_pos ih,if_neg (not_lt.mpr jh)]
  omega

private theorem match_end (a b : Bool) (N : ℕ) (rel : a = b ↔ N % 2 = 0) :
    alt a N = b := by
  unfold alt
  split
  · exact rel.mpr ‹_›
  · exact (show ∀ p q : Bool, p ≠ q → (!p) = q by decide) _ _ (mt rel.mp ‹_›)

private theorem match_alt (a : Bool) (N : ℕ) : a = alt a N ↔ N % 2 = 0 := by
  unfold alt
  split
  · simp [*]
  · cases a <;> simp [*]

private theorem height_step (n : Negative72) (N : ℕ) (x y : Points n N)
    (e : (pieces n N).graph.adj x y) : level y ≤ level x + 1 := by
  let g := pieces n N
  rcases g.edges e with ⟨a,b,rfl,rfl,h⟩|⟨i,u,v,rfl,rfl,h⟩
  · change b.val ≤ a.val + 1
    simp only [path] at h
    omega
  · rcases g.cases_emb i u with ⟨a,rfl⟩|hu <;>
      rcases g.cases_emb i v with ⟨b,rfl⟩|hv
    · have edge := (g.induced i a b).mp h
      rw [g.port,g.port]
      change (pin i b).val ≤ (pin i a).val + 1
      change (path N).adj (pin i a) (pin i b) at edge
      simp only [path] at edge
      omega
    · rw [g.port,hv]
      change i.val + 1 ≤ i.val + a.val + 1
      omega
    · rw [hu,g.port]
      change i.val + b.val ≤ i.val + 1 + 1
      omega
    · rw [hu,hv]
      exact Nat.le_succ _

private theorem sign_step (n : Negative72) (N : ℕ) (s : Paint72 (pieces n N).graph)
    (i : Fin N) :
    s.c (inl (pin i 0)) (inl (pin i 1)) ≠ s.c (inl (pin i 1)) (inl (pin i 2)) := by
  let g := pieces n N
  let t : Paint72 n.H :=
    ⟨fun u v => s.c (g.emb i u) (g.emb i v),fun _ _ => s.sym _ _,
      fun x y z e f h => s.good _ _ _
        ((g.part_iff i _ _).mpr e) ((g.part_iff i _ _).mpr f) ((g.part_iff i _ _).mpr h)⟩
  have h := n.forces t
  change s.c (g.emb i (g.l i 0)) (g.emb i (g.l i 1)) ≠
    s.c (g.emb i (g.l i 1)) (g.emb i (g.l i 2)) at h
  rw [g.port,g.port,g.port] at h
  exact h

private theorem force_end (n : Negative72) {N : ℕ} (large : 6 ≤ N)
    (s : Paint72 (pieces n N).graph) :
    s.c (inl (tip large 0)) (inl (tip large 1)) =
    s.c (inl (tip large 2)) (inl (tip large 3)) ↔ N % 2 = 0 := by
  have e := parity large (fun a b => s.c (inl a) (inl b)) (sign_step n N s)
  dsimp only at e
  rw [e,match_alt]

private theorem extend_end (n : Negative72) {N : ℕ} (large : 6 ≤ N)
    (a b : Bool) (rel : a = b ↔ N % 2 = 0) :
    ∃ s : Paint72 (pieces n N).graph,
    s.c (inl (tip large 0)) (inl (tip large 1)) = a ∧
    s.c (inl (tip large 2)) (inl (tip large 3)) = b := by
  choose p hp using align n (N := N) a
  obtain ⟨s,agree⟩ := (pieces n N).paint (basePaint a) p hp
  refine ⟨s,?_,?_⟩
  · rw [agree]
    rfl
  · rw [agree]
    change alt a (min N (N+1)) = b
    rw [min_eq_left (Nat.le_succ _)]
    exact match_end a b N rel

private noncomputable def build (n : Negative72) (same : Bool) (N : ℕ)
    (large : 6 ≤ N) (h : N % 2 = 0 ↔ same = true) : Distant72 same where
  V := Points n N
  H := (pieces n N).graph
  four := (pieces n N).four
    (fun _ _ _ _ _ _ _ _ xy xz _ yz _ _ => noTri N xy xz yz) (fun _ => n.four)
  p a := inl (tip large a)
  inj := Sum.inl_injective.comp (tip_inj large)
  first := ((pieces n N).base_iff _ _).mpr (.inl rfl)
  second := ((pieces n N).base_iff _ _).mpr (.inl rfl)
  level := level
  step := height_step n N
  gap := height_gap large
  extend a b e := extend_end n large a b (e.trans h.symm)
  forces s := (force_end n large s).trans h

end Chain72

/-- Six negative constraints force agreement and seven force opposition.
Both choices realise either allowed pair of colours and separate the signals
by at least four levels. -/
noncomputable def chain72 (n : Negative72) (same : Bool) : Distant72 same :=
  Chain72.build n same (if same then 6 else 7) (by cases same <;> decide)
    (by cases same <;> decide)

/-- The path is induced in the very graph returned by `chain72`.  Its
signal vertices occur at positions 0, 1, N and N+1. -/
theorem chain72_path (n : Negative72) (same : Bool) :
    let N : ℕ := if same then 6 else 7
    let d := chain72 n same
    ∃ f : Fin (N+2) → d.V, Function.Injective f ∧
      (∀ j : Fin 4, ∀ x : Fin (N+2), x.val = (if j.val < 2 then j.val else N + j.val - 2) →
        f x = d.p j) ∧
      (∀ x y, d.H.adj (f x) (f y) ↔ x.val + 1 = y.val ∨ y.val + 1 = x.val) ∧
      (∀ x y : Fin (N+2), x.val + 2 = y.val → ¬ d.H.adj (f x) (f y)) := by
  intro N d
  have large : 6 ≤ N := by unfold N; cases same <;> decide
  refine ⟨inl,Sum.inl_injective,?_,?_,?_⟩
  · intro j x hx
    exact congrArg inl (show x = Chain72.tip large j from Fin.ext hx)
  · exact fun x y => (Chain72.pieces n N).base_iff x y
  · intro x y h e
    have edge := ((Chain72.pieces n N).base_iff x y).mp e
    simp only [Chain72.path] at edge
    omega

end Price58.R6
