import JointRepair

namespace Erdos151.TwoReturn
open Erdos151.Return78 Erdos151.JointRepair

structure Roots (V : Type) where
  y : V
  l : V
  v : V
  w : V
  r : V
  c : V

variable {V : Type} (G : Graph V) (D U : V → Prop) (p : Roots V)

def Roots.base (p : Roots V) := [p.y,p.l,p.v,p.w]
def Roots.all (p : Roots V) := p.base ++ [p.r]
def H (z : V) := D z ∧ Triangle G p.v p.w z
def vertex (z : V) := D z ∧ G.adj p.r z
def L (z t : V) := vertex G D p z ∧ vertex G D p t ∧ G.adj z t
def M (z t : V) := L G D p z t ∧ MarkedIn G D z t
def F (z : V) := vertex G D p z ∧
  (Triangle G p.r p.c z ∨ ¬ MarkedIn G (fun _ => True) p.r z)
def isolated (E : V → V → Prop) (A : V → Prop) (z : V) :=
  A z ∧ ∀ t, A t → ¬ E z t

structure Row : Prop where
  sub : ∀ z, U z → vertex G D p z
  forced : ∀ z, F G D p z → isolated (L G D p) U z
  cover : ∀ z t, M G D p z t → ¬ (U z ∧ U t) →
    isolated (L G D p) U z ∨ isolated (L G D p) U t

structure Ordinary : Prop where
  free : NoFour G (fun _ => True)
  nd : p.all.Nodup
  out : ∀ i ∈ p.all, ¬ D i
  safe : Safe G (fun i => i ∈ p.all)
  spoke : ∀ i ∈ p.base, ∀ z, D z → G.adj i z → MarkedIn G (fun _ => True) i z
  single : ∀ i ∈ p.base, ∀ z t, D z → D t → ¬ Triangle G i z t
  pair : ∀ i ∈ p.base, ∀ j ∈ p.base, ∀ z, D z → Triangle G i j z →
    (i = p.w ∨ j = p.w) ∧ H G D p z
  crossing : ∀ i ∈ p.base, ∀ z, D z → Triangle G p.r i z → i = p.c

def empty : Graph Bool where
  adj _ _ := False
  symm := id
  loopless _ := id

def contacts : Bool → V → Prop
  | false => H G D p
  | true => U

def graph := output G empty (contacts G D U p)

variable {G D U p} {A : V → Prop} {B : Bool → Prop}

theorem independent (o : Ordinary G D p) {z t : V}
    (hz : H G D p z) (ht : H G D p t) : ¬ G.adj z t :=
  o.free p.v p.w z t trivial trivial trivial trivial hz.2.1 hz.2.2.1 ht.2.2.1
    hz.2.2.2 ht.2.2.2

theorem clique (o : Ordinary G D p) (u : Row G D U p) :
    NoFour (graph G D U p) (domain D) := by
  let f : Sum V Bool → V := Sum.elim id (fun b => if b then p.r else p.v)
  have lift : ∀ a b, (graph G D U p).adj a b → G.adj (f a) (f b) := by
    have side : ∀ b z, contacts G D U p b z → G.adj (f (.inr b)) z := by
      intro b z h
      cases b
      · exact h.2.2.1
      · exact (u.sub z h).2
    rintro (x|i) (y|j) h
    · exact h
    · exact G.symm (side j x h)
    · exact side i y h
    · exact False.elim h
  intro a b c d _ _ _ _ ab ac ad bc bd cd
  exact o.free (f a) (f b) (f c) (f d) trivial trivial trivial trivial
    (lift a b ab) (lift a c ac) (lift a d ad) (lift b c bc) (lift b d bd) (lift c d cd)

def Selection (G : Graph V) (D U : V → Prop) (p : Roots V)
    (A : V → Prop) (B : Bool → Prop) :=
  SafeIn (graph G D U p) (domain D) (parts A B)

theorem old_edge (o : Ordinary G D p) (s : Selection G D U p A B)
    {z t : V} (az : A z) (at' : A t) (e : G.adj z t) :
    MarkedIn G D z t ∨ (U z ∧ U t) := by
  obtain ⟨_,w,dw,zw,tw⟩ := s.2.1 (.inl z) (.inl t) az at' e
  rcases w with w|b
  · exact .inl ⟨e,w,dw,zw,tw⟩
  · cases b
    · exact False.elim (independent o zw tw e)
    · exact .inr ⟨zw,tw⟩

theorem ambient (o : Ordinary G D p) (u : Row G D U p)
    (s : Selection G D U p A B) : Safe G A := by
  refine ⟨fun _ _ => trivial, ?_, ?_⟩
  · intro z t az at' e
    rcases old_edge o s az at' e with ⟨_,w,_,zw,tw⟩|⟨uz,ut⟩
    · exact ⟨e,w,trivial,zw,tw⟩
    · exact ⟨e,p.r,trivial,G.symm (u.sub z uz).2,G.symm (u.sub t ut).2⟩
  · intro z t w az at' aw h
    exact s.2.2 (.inl z) (.inl t) (.inl w) az at' aw ⟨h.1,h.2.1,h.2.2⟩

theorem missH (o : Ordinary G D p) (s : Selection G D U p A B)
    (b : B false) {z : V} (az : A z) (hz : H G D p z) : False := by
  obtain ⟨_,w,_,hw,zw⟩ := s.2.1 (.inr false) (.inl z) b az hz
  cases w with
  | inl t => exact independent o hz hw zw
  | inr _ => exact hw

theorem missIso (u : Row G D U p) (s : Selection G D U p A B)
    (b : B true) {z : V} (az : A z) (iz : isolated (L G D p) U z) : False := by
  obtain ⟨_,w,_,hw,zw⟩ := s.2.1 (.inr true) (.inl z) b az iz.1
  cases w with
  | inl t => exact iz.2 t hw ⟨u.sub z iz.1,u.sub t hw,zw⟩
  | inr _ => exact hw

theorem single_root (o : Ordinary G D p) (u : Row G D U p)
    (s : Selection G D U p A B) (b : B true) :
    (∀ z, A z → G.adj p.r z → MarkedIn G (fun _ => True) p.r z) ∧
    (∀ z t, A z → A t → ¬ Triangle G p.r z t) ∧
    (∀ i ∈ p.base, ∀ z, A z → ¬ Triangle G p.r i z) := by
  have sub : ∀ z, A z → D z := fun z h => s.1 (.inl z) h
  have off : ∀ z, A z → ¬ F G D p z :=
    fun z h f => missIso u s b h (u.forced z f)
  refine ⟨?_,?_,?_⟩
  · intro z az rz
    exact Classical.byContradiction fun n => off z az ⟨⟨sub z az,rz⟩,.inr n⟩
  · intro z t az at' h
    have n : ¬ (U z ∧ U t) := fun k =>
      s.2.2 (.inr true) (.inl z) (.inl t) b az at' ⟨k.1,k.2,h.2.2⟩
    have m := (old_edge o s az at' h.2.2).resolve_right n
    exact (u.cover z t ⟨⟨⟨sub z az,h.1⟩,⟨sub t at',h.2.1⟩,h.2.2⟩,m⟩ n).elim
      (missIso u s b az) (missIso u s b at')
  · intro i hi z az h
    have eq := o.crossing i hi z (sub z az) h
    subst i
    exact off z az ⟨⟨sub z az,h.2.1⟩,.inl h⟩

theorem putBack (o : Ordinary G D p) (u : Row G D U p)
    (s : Selection G D U p A B) {k : List V} (sub : k ⊆ p.all)
    (hw : p.w ∈ k → B false) (hr : p.r ∈ k → B true) :
    Safe G (fun z => A z ∨ z ∈ k) := by
  have d : ∀ z, A z → D z := fun z h => s.1 (.inl z) h
  have casesK : ∀ i ∈ k, i ∈ p.base ∨ i = p.r := by
    intro i hi
    simpa [Roots.all] using sub hi
  have one : ∀ i ∈ k, ∀ z t, A z → A t → ¬ Triangle G i z t := by
    intro i hi z t az at'
    rcases casesK i hi with j|rfl
    · exact o.single i j z t (d z az) (d t at')
    · exact (single_root o u s (hr hi)).2.1 z t az at'
  have two : ∀ i ∈ k, ∀ j ∈ k, ∀ z, A z → ¬ Triangle G i j z := by
    intro i hi j hj z az h
    rcases casesK i hi with ib|rfl <;> rcases casesK j hj with jb|rfl
    · obtain ⟨w,hz⟩ := o.pair i ib j jb z (d z az) h
      exact missH o s (hw (w.elim (fun e => e ▸ hi) (fun e => e ▸ hj))) az hz
    · exact (single_root o u s (hr hj)).2.2 i ib z az ⟨G.symm h.1,h.2.2,h.2.1⟩
    · exact (single_root o u s (hr hi)).2.2 j jb z az h
    · exact G.loopless _ h.1
  have cov : Covers G (fun _ => True) (fun i => i ∈ k) (fun _ z => ¬ A z) := by
    refine ⟨⟨fun _ _ => trivial, ?_, ?_⟩, ?_, ?_, ?_⟩
    · exact fun i j hi hj => o.safe.2.1 i j (sub hi) (sub hj)
    · exact fun i j t hi hj ht => o.safe.2.2 i j t (sub hi) (sub hj) (sub ht)
    · intro i z hi _ e nn
      have az := Classical.byContradiction nn
      rcases casesK i hi with ib|rfl
      · exact o.spoke i ib z (d z az) e
      · exact (single_root o u s (hr hi)).1 z az e
    · intro i z t hi _ _ h _
      by_cases az : A z
      · exact .inr fun at' => one i hi z t az at' h
      · exact .inl az
    · exact fun i j z hi hj _ h => .inl fun az => two i hi j hj z az h
  exact restore G _ cov (ambient o u s) (fun _ h => h) (fun _ _ _ az n => n az)

def Cap (G : Graph V) (C : Nat) :=
  ∀ a : List V, a.Nodup → Safe G (fun z => z ∈ a) → a.length ≤ C

theorem four_cases (o : Ordinary G D p) (u : Row G D U p) {C : Nat} (capG : Cap G C)
    (a : List V) (b : List Bool) (ha : a.Nodup) (hb : b.Nodup)
    (s : Selection G D U p (fun z => z ∈ a) (fun i => i ∈ b)) :
    a.length + b.length + 3 ≤ C := by
  have pay : ∀ k : List V, k.Sublist p.all → (p.w ∈ k → false ∈ b) →
      (p.r ∈ k → true ∈ b) → b.length + 3 ≤ k.length → a.length + b.length + 3 ≤ C := by
    intro k sk w r len
    have nd : (a ++ k).Nodup := List.nodup_append.mpr
      ⟨ha,sk.nodup o.nd,fun z hz t ht e => o.out t (sk.subset ht)
        (e ▸ (show D z from s.1 (.inl z) hz))⟩
    have h := capG (a ++ k) nd (by
      simp only [List.mem_append]
      exact putBack o u s sk.subset w r)
    rw [List.length_append] at h
    omega
  have short : [p.y,p.l,p.v].Sublist p.base :=
    .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ .slnil)))
  have noR : ([] : List V).Sublist [p.r] := .cons _ .slnil
  have nd := o.nd
  simp [Roots.all,Roots.base] at nd
  by_cases h : false ∈ b <;> by_cases t : true ∈ b
  · have le := hb.length_le_of_subset (show b ⊆ [false,true] by
      intro i _
      cases i <;> simp)
    exact pay p.all (.refl _) (fun _ => h) (fun _ => t)
      (by simpa [Roots.all,Roots.base] using (show b.length ≤ 2 from le))
  · have le := hb.length_le_of_subset (show b ⊆ [false] by
      intro i hi
      cases i
      · simp
      · exact False.elim (t hi))
    apply pay _ ((List.Sublist.refl p.base).append noR) (fun _ => h)
    · simp [Roots.base]
      grind
    · simpa [Roots.base] using (show b.length ≤ 1 from le)
  · have le := hb.length_le_of_subset (show b ⊆ [true] by
      intro i hi
      cases i
      · exact False.elim (h hi)
      · simp)
    refine pay _ (short.append (.refl [p.r])) ?_ (fun _ => t) ?_
    · simp
      grind
    · simpa using (show b.length ≤ 1 from le)
  · have le := hb.length_le_of_subset (show b ⊆ [] by
      intro i hi
      cases i
      · exact False.elim (h hi)
      · exact False.elim (t hi))
    apply pay _ (short.append noR)
    · simp
      grind
    · simp
      grind
    · simpa using (show b.length ≤ 0 from le)


theorem split (l : List (Sum V Bool)) (nd : l.Nodup) :
    ∃ (a : List V) (b : List Bool), a.Nodup ∧ b.Nodup ∧ l.length = a.length + b.length ∧
      (fun z => z ∈ l) = parts (fun z => z ∈ a) (fun i => i ∈ b) := by
  induction l with
  | nil =>
    refine ⟨[],[],.nil,.nil,rfl,?_⟩
    funext z
    cases z <;> simp [parts]
  | cons x l ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    obtain ⟨a,b,ha,hb,len,e⟩ := ih d
    have left : ∀ z, Sum.inl z ∈ l ↔ z ∈ a := fun z => Iff.of_eq (congrFun e (.inl z))
    have right : ∀ i, Sum.inr i ∈ l ↔ i ∈ b := fun i => Iff.of_eq (congrFun e (.inr i))
    cases x with
    | inl z =>
      refine ⟨z::a,b,List.nodup_cons.mpr ⟨fun h => n ((left z).mpr h),ha⟩,hb,?_,?_⟩
      · simp only [List.length_cons]; omega
      · funext w
        cases w <;> simp [parts,left,right]
    | inr i =>
      refine ⟨a,i::b,ha,List.nodup_cons.mpr ⟨fun h => n ((right i).mpr h),hb⟩,?_,?_⟩
      · simp only [List.length_cons]; omega
      · funext w
        cases w <;> simp [parts,left,right]

def Enum {T : Type} (P : T → Prop) (l : List T) := l.Nodup ∧ ∀ x, x ∈ l ↔ P x
def labels (a : List V) : List (Sum V Bool) := a.map Sum.inl ++ [.inr false,.inr true]

theorem enumerate {a : List V} (e : Enum D a) : Enum (domain D) (labels a) := by
  have nd : (a.map (Sum.inl : V → Sum V Bool)).Nodup := by
    have h := e.1
    clear e
    induction a with
    | nil => exact .nil
    | cons x l ih =>
      obtain ⟨n,d⟩ := List.nodup_cons.mp h
      exact List.nodup_cons.mpr ⟨by simpa using n,ih d⟩
  refine ⟨List.nodup_append.mpr ⟨nd,by simp,?_⟩,?_⟩
  · intro x hx y hy eq
    subst y
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    simp at hy
  · rintro (z|i)
    · simp [labels,domain,e.2]
    · cases i <;> simp [labels,domain]

def Bound {T : Type} (g : Graph T) (d : T → Prop) (C : Nat) :=
  ∀ l : List T, l.Nodup → SafeIn g d (fun z => z ∈ l) → l.length + 3 ≤ C

theorem two_site_return (o : Ordinary G D p) (u : Row G D U p) {C : Nat}
    (capG : Cap G C) {a : List V} (e : Enum D a) :
    Enum (domain D) (labels a) ∧ (labels a).length = a.length + 2 ∧
    NoFour (graph G D U p) (domain D) ∧ Bound (graph G D U p) (domain D) C := by
  refine ⟨enumerate e,by simp [labels],clique o u,?_⟩
  intro l nd safe
  obtain ⟨xs,bs,hx,hb,len,eq⟩ := split l nd
  rw [eq] at safe
  rw [len]
  exact four_cases o u capG xs bs hx hb safe

/-- Only the smaller-cap order comparison is used. -/
theorem boundary (o : Ordinary G D p) (u : Row G D U p) {C : Nat}
    (capG : Cap G C) {a : List V} (e : Enum D a) (ram : Nat → Nat)
    (size : ram (C-3) - 1 ≤ a.length)
    (smaller : ∀ (g : Graph (Sum V Bool)) (d : Sum V Bool → Prop) (l : List (Sum V Bool)),
      Enum d l → NoFour g d →
      (∀ s : List (Sum V Bool), s.Nodup → SafeIn g d (fun z => z ∈ s) → s.length ≤ C-3) →
      l.length ≤ ram (C-3)) : False := by
  obtain ⟨en,len,free,bd⟩ := two_site_return o u capG e
  have h := smaller _ _ _ en free (by
    intro s nd safe
    have := bd s nd safe
    omega)
  omega

#print axioms clique
#print axioms old_edge
#print axioms ambient
#print axioms missH
#print axioms missIso
#print axioms single_root
#print axioms putBack
#print axioms four_cases
#print axioms split
#print axioms enumerate
#print axioms two_site_return
#print axioms boundary
end Erdos151.TwoReturn
