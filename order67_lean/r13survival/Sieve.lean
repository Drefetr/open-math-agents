import order67_lean.r13survival.Light

/-! The pair sieve in Seeds.py. A word is represented by a symmetric
paint, read only on the edges of the root link. Each of the two smaller
families still contains the designated string of the old word. -/

namespace Erdos151.Order67.R13
open Reduction Exterior41
open scoped Classical

namespace Sieve

abbrev Spokes := V → Bool
abbrev Family := Spokes → Prop

/-- A single star sees only the frozen exterior, away from the other star. -/
def Star (Q : Host) (x y z : V) (c : Paint) (f : Spokes) : Prop :=
  ∀ i j, (minus Q x).adj y i → (minus Q x).adj y j → (minus Q x).adj i j →
    i ≠ z → j ≠ z → ¬ (f i = c i j ∧ c i j = f j)

/-- The spoke positions shared with the root or with the opposite endpoint. -/
def View (Q : Host) (x y z i : V) : Prop :=
  (minus Q x).adj y i ∧ i ≠ z ∧ (Q.adj x i ∨ Q.adj z i)

def projected (Q : Host) (x y z : V) (c : Paint) : Family :=
  fun f => ∃ h, Star Q x y z c h ∧ ∀ i, View Q x y z i → f i = h i

def Listed (Q : Host) (x y z : V) (F : Family) : Prop :=
  ∃ c : Paint, (∀ i j, c i j = c j i) ∧ F = projected Q x y z c

/-- Minimal among listed families retaining this specific projected string. -/
structure Anchored (P : Family → Prop) (f : Spokes) (F : Family) : Prop where
  listed : P F
  anchor : F f
  minimal : ∀ H, P H → H f → (∀ g, H g → F g) → ∀ g, F g → H g

def Legal (Q : Host) (x y z : V) (f g : Spokes) (t : Bool) : Prop :=
  ∀ i, (minus Q x).adj y i → (minus Q x).adj z i → ¬ (f i = t ∧ g i = t)

/-- The visible pattern of the two stars and its fixed group of outside edges. -/
structure Pattern (Q : Host) (x y z : V) (w : Paint) (f g : Spokes) (t : Bool)
    (u : Paint) : Prop where
  pair : u y z = t
  left : ∀ i, Q.adj x i → Q.adj y i → i ≠ z → u y i = f i
  right : ∀ i, Q.adj x i → Q.adj z i → i ≠ y → u z i = g i
  fixed : ∀ i j, Q.adj x i → Q.adj x j → Q.adj i j →
    i ≠ y → i ≠ z → j ≠ y → j ≠ z → u i j = w i j

def SupportedBy (Q : Host) (x y z : V) (D : Paint → Prop) (w : Paint)
    (A B : Family → Prop) : Prop :=
  ∃ F H f₀ g₀, Anchored A f₀ F ∧ Anchored B g₀ H ∧
    Legal Q x y z f₀ g₀ (w y z) ∧ Pattern Q x y z w f₀ g₀ (w y z) w ∧
    ∀ f g t, F f → H g → Legal Q x y z f g t →
      ∃ u, D u ∧ Pattern Q x y z w f g t u

def Supported (Q : Host) (x y z : V) (D : Paint → Prop) (w : Paint) : Prop :=
  SupportedBy Q x y z D w (Listed Q x y z) (Listed Q x z y)

def Pair (Q : Host) (x y z : V) : Prop :=
  Q.adj x y ∧ Q.adj x z ∧ Q.adj y z ∧ degree Q y = 8 ∧ degree Q z = 8

def Blocking (Q : Host) (x : V) (w : Paint) : Prop :=
  (∀ i j, w i j = w j i) ∧ ∀ f : Spokes,
    ∃ i j, Q.adj x i ∧ Q.adj x j ∧ Q.adj i j ∧ f i = w i j ∧ w i j = f j

def Actual (Q : Host) (x : V) (w : Paint) : Prop :=
  (∀ i j, w i j = w j i) ∧ ∃ c, Good (minus Q x) c ∧
    ∀ i j, Q.adj x i → Q.adj x j → Q.adj i j → w i j = c i j

def step (Q : Host) (x y z : V) (D : Paint → Prop) (w : Paint) : Prop :=
  D w ∧ Supported Q x y z D w

/-- Any schedule, including several full sweeps or partial sweeps. -/
def run (Q : Host) (x : V) : List (V × V) → Paint → Prop
  | [] => Blocking Q x
  | (y,z) :: tail => step Q x y z (run Q x tail)

private def vectors : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun _ => false]
  | n+1 => [false,true].flatMap fun b =>
      (vectors n).map fun f i => Fin.cases b f i

private theorem vectors_all {n : Nat} (f : Fin n → Bool) : f ∈ vectors n := by
  induction n with
  | zero =>
    have : f = fun _ => false := by funext i; exact Fin.elim0 i
    simp [vectors,this]
  | succ n ih =>
    rw [vectors]
    refine List.mem_flatMap.mpr ⟨f 0,by cases f 0 <;> simp,
      List.mem_map.mpr ⟨_,ih (fun i => f i.succ),?_⟩⟩
    funext i
    cases i using Fin.cases <;> rfl

private theorem smaller {α : Type} {F H : α → Prop} (sub : ∀ g, H g → F g)
    (L : List α) : L.countP (fun g => decide (H g)) ≤ L.countP (fun g => decide (F g)) ∧
    (∀ f ∈ L, F f → ¬ H f →
      L.countP (fun g => decide (H g)) < L.countP (fun g => decide (F g))) := by
  induction L with
  | nil => simp
  | cons g L ih =>
    have le := ih.1
    simp only [List.countP_cons,decide_eq_true_eq]
    constructor
    · by_cases h : H g
      · simp [h,sub _ h,le]
      · simp [h]; omega
    · intro f mem yes no
      rcases List.mem_cons.mp mem with eq|mem
      · subst f; simp [yes,no]; omega
      · have lt := ih.2 f mem yes no
        by_cases h : H g
        · simp [h,sub _ h,lt]
        · simp [h]; omega

variable {Q : Host} {x y z : V} {c w : Paint} {f g : Spokes} {t : Bool}

theorem select {A : Family → Prop} {G : Family} (a : A G) (hf : G f) :
    ∃ F, Anchored A f F ∧ ∀ h, F h → G h := by
  let P (F : Family) := A F ∧ F f ∧ ∀ h, F h → G h
  obtain ⟨F,⟨cF,inF,sub⟩,least⟩ :=
    minimise (fun F : Family => (vectors 67).countP (fun h => decide (F h))) P
      G ⟨a,hf,fun _ h => h⟩
  refine ⟨F,⟨cF,inF,?_⟩,sub⟩
  intro H list keep le h hh
  apply Classical.byContradiction
  intro no
  exact least H ⟨list,keep,fun i hi => sub i (le i hi)⟩
    ((smaller le _).2 h (vectors_all h) hh no)

theorem shrink (sym : ∀ i j, c i j = c j i) (hf : projected Q x y z c f) :
    ∃ F, Anchored (Listed Q x y z) f F ∧ ∀ h, F h → projected Q x y z c h :=
  select ⟨c,sym,rfl⟩ hf

/-- Enlarging the candidate catalogue (for example, to include every
eight-link and every group ordering) may change both minimal families.
Select smaller ones retaining exactly the same two designated strings. -/
theorem Supported.enlarge {D : Paint → Prop} {A B : Family → Prop}
    (h : Supported Q x y z D w) (a : ∀ F, Listed Q x y z F → A F)
    (b : ∀ H, Listed Q x z y H → B H) :
    SupportedBy Q x y z D w A B := by
  obtain ⟨F,H,f₀,g₀,p,q,legal,original,all⟩ := h
  obtain ⟨F',p',subF⟩ := select (a F p.listed) p.anchor
  obtain ⟨H',q',subH⟩ := select (b H q.listed) q.anchor
  exact ⟨F',H',f₀,g₀,p',q',legal,original,
    fun f g t hf hg ok => all f g t (subF _ hf) (subH _ hg) ok⟩

private theorem ne_of_adj {i j : V} (e : Q.adj i j) : i ≠ j :=
  fun eq => Q.loopless _ (eq ▸ e)

theorem old_spokes (old : Good (minus Q x) c) (y z : V) :
    projected Q x y z c (c y) := by
  refine ⟨c y,?_,fun _ _ => rfl⟩
  rintro i j yi yj ij _ _ ⟨a,b⟩
  exact old.2 y i j yi ij ((minus Q x).symm yj) ⟨a,b.trans (old.1 y j)⟩

theorem old_legal (old : Good (minus Q x) c) (yz : (minus Q x).adj y z) :
    Legal Q x y z (c y) (c z) (c y z) := by
  rintro i yi zi ⟨a,b⟩
  exact old.2 y z i yz zi ((minus Q x).symm yi)
    ⟨b.symm,b.trans (a.symm.trans (old.1 y i))⟩

/-- Restore y first with z still deleted. The second restoration has
exactly one new type of constraint, on triangles through the pair. -/
theorem recolour (old : Good (minus Q x) c) (yz : Q.adj y z)
    (fy : Star Q x y z c f) (gz : Star Q x z y c g) (ok : Legal Q x y z f g t) :
    ∃ d, Good (minus Q x) d ∧ d y z = t ∧
      (∀ i, i ≠ y → i ≠ z → d y i = f i ∧ d z i = g i) ∧
      ∀ i j, i ≠ y → i ≠ z → j ≠ y → j ≠ z → d i j = c i j := by
  let R := minus Q x
  have prior : Good (minus (minus R z) y) c :=
    ⟨old.1,fun i j k a b h => old.2 i j k a.1.1 b.1.1 h.1.1⟩
  obtain ⟨a,goodA,left,awayY⟩ := colour_star prior f
    (fun i j yi yj ij => fy i j yi.1 yj.1 ij.1 ij.2.1 ij.2.2)
  let u (i : V) := if i = y then t else g i
  have valid (i j) (zi : R.adj z i) (zj : R.adj z j) (ij : R.adj i j) :
      ¬ (u i = a i j ∧ a i j = u j) := by
    rintro ⟨e,h⟩
    by_cases iy : i = y
    · subst i
      have jy := Ne.symm (ne_of_adj ij)
      rw [show u y = t from if_pos rfl, left j jy] at e
      rw [left j jy, show u j = g j from if_neg jy] at h
      exact ok j ij zj ⟨e.symm,(e.trans h).symm⟩
    by_cases jy : j = y
    · subst j
      rw [show u i = g i from if_neg iy,goodA.1 i y,left i iy] at e
      rw [goodA.1 i y,left i iy,show u y = t from if_pos rfl] at h
      exact ok i (R.symm ij) zi ⟨h,e.trans h⟩
    rw [show u i = g i from if_neg iy,awayY i j iy jy] at e
    rw [show u j = g j from if_neg jy,awayY i j iy jy] at h
    exact gz i j zi zj ij iy jy ⟨e,h⟩
  obtain ⟨d,goodD,right,awayZ⟩ := colour_star goodA u valid
  refine ⟨d,goodD,?_,?_,?_⟩
  · rw [goodD.1 y z,right y (ne_of_adj yz)]
    exact if_pos rfl
  · intro i iy iz
    rw [awayZ y i (ne_of_adj yz) iz,left i iy,right i iz]
    exact ⟨rfl,if_neg iy⟩
  · intro i j iy iz jy jz
    exact (awayZ i j iz jz).trans (awayY i j iy jy)

/-- Each projected string lifts with the very same exterior colours.
The hidden spokes in each lift are independent of the other lift. -/
theorem lift_projected (old : Good (minus Q x) c)
    (agree : ∀ i j, Q.adj x i → Q.adj x j → Q.adj i j → w i j = c i j)
    (xy : Q.adj x y) (xz : Q.adj x z) (yz : Q.adj y z)
    (yf : projected Q x y z c f) (zg : projected Q x z y c g)
    (ok : Legal Q x y z f g t) :
    ∃ d, Good (minus Q x) d ∧ Pattern Q x y z w f g t d := by
  obtain ⟨a,ya,left⟩ := yf
  obtain ⟨b,zb,right⟩ := zg
  have compatible : Legal Q x y z a b t := by
    intro i yi zi eq
    apply ok i yi zi
    rw [left i ⟨yi,Ne.symm (ne_of_adj zi),.inr zi.1⟩,
      right i ⟨zi,Ne.symm (ne_of_adj yi),.inr yi.1⟩]
    exact eq
  obtain ⟨d,good,pair,star,away⟩ := recolour old yz ya zb compatible
  refine ⟨d,good,⟨pair,?_,?_,?_⟩⟩
  · intro i xi yi iz
    exact (star i (Ne.symm (ne_of_adj yi)) iz).1.trans
      (left i ⟨⟨yi,Ne.symm (ne_of_adj xy),Ne.symm (ne_of_adj xi)⟩,iz,.inl xi⟩).symm
  · intro i xi zi iy
    exact (star i iy (Ne.symm (ne_of_adj zi))).2.trans
      (right i ⟨⟨zi,Ne.symm (ne_of_adj xz),Ne.symm (ne_of_adj xi)⟩,iy,.inl xi⟩).symm
  · intro i j xi xj ij iy iz jy jz
    exact (away i j iy iz jy jz).trans (agree i j xi xj ij).symm

theorem actual_blocking (bad : ¬ Colourable Q) (real : Actual Q x w) :
    Blocking Q x w := by
  obtain ⟨sym,c,old,agree⟩ := real
  refine ⟨sym,?_⟩
  intro f
  obtain ⟨i,j,xi,xj,ij,eq⟩ := blocked bad old f
  exact ⟨i,j,xi,xj,ij,by rw [agree i j xi xj ij]; exact eq⟩

/-- This support argument works for every adjacent pair. The finite
sieve needs it only when both positions are light. -/
theorem actual_supported (real : Actual Q x w)
    (xy : Q.adj x y) (xz : Q.adj x z) (yz : Q.adj y z) :
    Supported Q x y z (Actual Q x) w := by
  obtain ⟨_,c,old,agree⟩ := real
  obtain ⟨F,anchorY,subY⟩ := shrink old.1 (old_spokes old y z)
  obtain ⟨H,anchorZ,subZ⟩ := shrink old.1 (old_spokes old z y)
  refine ⟨F,H,c y,c z,anchorY,anchorZ,?_,?_,?_⟩
  · rw [agree y z xy xz yz]
    exact old_legal old ⟨yz,Ne.symm (ne_of_adj xy),Ne.symm (ne_of_adj xz)⟩
  · exact ⟨rfl,fun i xi yi _ => agree y i xy xi yi,fun i xi zi _ => agree z i xz xi zi,
      fun _ _ _ _ _ _ _ _ _ => rfl⟩
  · intro f g t hf hg ok
    obtain ⟨d,good,pattern⟩ :=
      lift_projected old agree xy xz yz (subY _ hf) (subZ _ hg) ok
    exact ⟨d,⟨good.1,d,good,fun _ _ _ _ _ => rfl⟩,pattern⟩

theorem Supported.mono {D E : Paint → Prop} (h : Supported Q x y z D w)
    (sub : ∀ u, D u → E u) : Supported Q x y z E w := by
  obtain ⟨F,H,f₀,g₀,a,b,legal,original,all⟩ := h
  refine ⟨F,H,f₀,g₀,a,b,legal,original,?_⟩
  intro f g t hf hg ok
  obtain ⟨u,mem,pattern⟩ := all f g t hf hg ok
  exact ⟨u,sub u mem,pattern⟩

def Stable (Q : Host) (x : V) (D : Paint → Prop) : Prop :=
  ∀ y z, Pair Q x y z → ∀ w, D w → Supported Q x y z D w

theorem actual_stable (Q : Host) (x : V) : Stable Q x (Actual Q x) :=
  fun _ _ pair _ real => actual_supported real pair.1 pair.2.1 pair.2.2.1

theorem Stable.survive {D : Paint → Prop} (h : Stable Q x D)
    (initial : ∀ u, D u → Blocking Q x u)
    (L : List (V × V)) (pairs : ∀ p ∈ L, Pair Q x p.1 p.2) :
    ∀ u, D u → run Q x L u := by
  induction L with
  | nil => exact initial
  | cons p L ih =>
    obtain ⟨y,z⟩ := p
    have sub := ih fun p hp => pairs p (List.mem_cons_of_mem _ hp)
    intro u hu
    exact ⟨sub u hu,(h y z (pairs (y,z) List.mem_cons_self) u hu).mono sub⟩

theorem actual_survive (bad : ¬ Colourable Q)
    (L : List (V × V)) (pairs : ∀ p ∈ L, Pair Q x p.1 p.2) :
    ∀ w, Actual Q x w → run Q x L w :=
  (actual_stable Q x).survive (fun _ => actual_blocking bad) L pairs

end Sieve

/-- Nonempty family of blocking words supported in its own groups.
No global colouring or realisability hypothesis enters this test. -/
def SieveTest (Q : Host) (x : V) : Prop :=
  ∃ D : Paint → Prop, (∃ w, D w) ∧ (∀ u, D u → Sieve.Blocking Q x u) ∧ Sieve.Stable Q x D

variable {Q : Host} {x : V}

theorem sieve_test (m : Minimal Q) (s : support Q x) : SieveTest Q x := by
  obtain ⟨y,xy⟩ := s
  obtain ⟨c,old⟩ := unrestricted m (Q.symm xy)
  exact ⟨Sieve.Actual Q x,⟨c,old.1,c,old,fun _ _ _ _ _ => rfl⟩,
    fun _ => Sieve.actual_blocking m.1,Sieve.actual_stable Q x⟩

theorem SieveTest.nonempty (h : SieveTest Q x) (L : List (V × V))
    (pairs : ∀ p ∈ L, Sieve.Pair Q x p.1 p.2) : ∃ u, Sieve.run Q x L u := by
  obtain ⟨D,⟨u,hu⟩,initial,stable⟩ := h
  exact ⟨u,stable.survive initial L pairs u hu⟩

end Erdos151.Order67.R13
