import order67_lean.master.CutBounds
import order67_lean.selection32.Covering

/-! In a minimal inconsistent collection of exterior positions, each
vertex has a non-bipartite link. An edge that may be the only
monochromatic edge of that link must have both endpoints outside the
entire exterior set. -/
namespace Erdos151.Order67.Master.Peel
open Reduction Exterior41 Selection32
open scoped Classical
variable {G : Host} {S T : Set67} {v : V}
set_option maxHeartbeats 3000000

def kept (S T : Set67) : Set67 := fun x => S x → T x
def drop (T : Set67) (v : V) : Set67 := fun x => T x ∧ x ≠ v
def near (G : Host) (S T : Set67) (v : V) : Set67 :=
  fun x => kept S T x ∧ (marked G).adj v x

noncomputable def paint (G : Host) (S : Set67) (b : V → V → Bool) : Sign V :=
  fun x y => if (marked G).adj x y ∧ (S x ∨ S y) then some (b x y) else none

def ok (s : Sign V) (x y z : V) : Prop :=
  Has s false x y z ↔ Has s true x y z

def possible (G : Host) (S T : Set67) : Prop :=
  ∃ b : V → V → Bool, (∀ x y, b x y = b y x) ∧
    ∀ x y z, kept S T x → kept S T y → kept S T z →
      Tri (marked G) x y z → ok (paint G S b) x y z

private theorem rot {s : Sign V} {x y z : V} (h : ok s y z x) : ok s x y z := by
  simpa only [ok,Has,or_assoc,or_left_comm,or_comm] using h

theorem blocked (stop : NoSigning G) (pos : ∃ v, S v ∧ support (marked G) v) :
    ¬ possible G S S := by
  obtain ⟨x,hx,y,e⟩ := pos
  rintro ⟨b,s,h⟩
  apply stop (paint G S b)
  refine ⟨?_,?_,fun i j k => h i j k id id id,x,y,b x y,by simp [paint,e,hx]⟩
  · intro i j
    have sym : (marked G).adj i j ↔ (marked G).adj j i :=
      ⟨fun e => (marked G).symm e,fun e => (marked G).symm e⟩
    simp only [paint,sym,or_comm,s i j]
  intro i j a eq
  by_cases hit : (marked G).adj i j
  · exact hit
  simp [paint,hit] at eq

theorem inhabited (bad : ¬ possible G S T) : ∃ x, T x := by
  apply Classical.byContradiction
  intro none
  apply bad
  refine ⟨fun _ _ => true,fun _ _ => rfl,?_⟩
  intro x y z hx hy hz _
  have no (i) (hi : kept S T i) : ¬ S i := fun a => none ⟨i,hi a⟩
  simp [ok,Has,paint,no x hx,no y hy,no z hz]

private theorem extend_paint {b : V → V → Bool} {q : V → Bool}
    (sym : ∀ x y, b x y = b y x)
    (h : ∀ x y z, kept S (drop T v) x → kept S (drop T v) y → kept S (drop T v) z →
      Tri (marked G) x y z → ok (paint G S b) x y z)
    (sv : S v)
    (adjust : ∀ x y, near G S T v x → near G S T v y → (marked G).adj x y →
      q x = q y → (S x ∨ S y) ∧ q x ≠ b x y) :
    possible G S T := by
  let f := fun x y => if x = v then q y else if y = v then q x else b x y
  have atV (x y) (hx : kept S T x) (hy : kept S T y) (t : Tri (marked G) v x y) :
      ok (paint G S f) v x y := by
    have nx : x ≠ v := fun e => (marked G).loopless _ (e ▸ t.1)
    have ny : y ≠ v := fun e => (marked G).loopless _ (e ▸ t.2.2)
    have up := adjust x y ⟨hx,t.1⟩ ⟨hy,(marked G).symm t.2.2⟩ t.2.1
    simp only [ok,Has,paint,t.1,t.2.1,t.2.2,sv,true_or,or_true,true_and,if_true,
      f,nx,ny,if_false]
    by_cases eq : q x = q y
    · obtain ⟨yes,no⟩ := up eq
      cases a : q x <;> cases c : q y <;> cases e : b x y <;> simp [yes,a,c,e] at eq no ⊢
    cases a : q x <;> cases c : q y <;> simp [a,c] at eq ⊢
  refine ⟨f,?_,?_⟩
  · intro i j
    by_cases a : i = v <;> by_cases c : j = v <;> simp [f,a,c,sym i j]
  intro x y z hx hy hz t
  by_cases a : x = v
  · subst x
    exact atV y z hy hz t
  by_cases c : y = v
  · subst y
    exact rot (atV z x hz hx t.rotate)
  by_cases d : z = v
  · subst z
    exact rot (rot (atV x y hx hy t.rotate.rotate))
  have old := h x y z (fun p => ⟨hx p,a⟩) (fun p => ⟨hy p,c⟩) (fun p => ⟨hz p,d⟩) t
  simpa [ok,Has,paint,f,a,c,d] using old

theorem local_forcing (bad : ¬ possible G S T) (sv : S v)
    (earlier : possible G S (drop T v)) :
    (¬ Link.Bip (marked G) (near G S T v)) ∧
    ∀ {p i j}, Link.Defect (marked G) (near G S T v) p i j → ¬ S i ∧ ¬ S j := by
  obtain ⟨b,sym,h⟩ := earlier
  constructor
  · rintro ⟨p,r⟩
    exact bad (extend_paint (q := p) sym h sv fun x y hx hy e eq => (r x y hx hy e eq).elim)
  intro p i j d
  have miss : ¬ (S i ∨ S j) := by
    intro yes
    let q := fun x => if p x then !(b i j) else b i j
    apply bad
    refine extend_paint (q := q) sym h sv ?_
    intro x y hx hy e eq
    have same : p x = p y := by
      cases a : p x <;> cases c : p y <;> cases f : b i j <;> simp [q,a,c,f] at eq ⊢
    rcases d.unique x y hx hy e same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨yes,by simp [q,d.pi']⟩
    exact ⟨yes.symm,by simp [q,d.pj',sym x y]⟩
  exact ⟨fun e => miss (.inl e),fun e => miss (.inr e)⟩

end Erdos151.Order67.Master.Peel
