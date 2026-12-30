import Fifteen

/-! Restoration for two paid pairs and two extra roots. -/
namespace Erdos151.SixCycle
open Erdos151.Return78 Erdos151.JointRepair
structure Roots (V : Type) where
  y : V
  l : V
  v : V
  w : V
  u : V
  x : V

variable {V : Type} {G : Graph V} {D : V → Prop} {p : Roots V}
def Roots.base (p : Roots V) := [p.y,p.l,p.v,p.w]
def Roots.all (p : Roots V) := p.base ++ [p.u,p.x]

def H (G : Graph V) (p : Roots V) (z : V) := Triangle G p.v p.w z
def Q (G : Graph V) (p : Roots V) (z : V) :=
  G.adj p.u z ∧ G.adj p.x z ∧ ¬ H G p z
def Side (G : Graph V) (p : Roots V) (r z : V) :=
  G.adj r z ∧ ¬ H G p z ∧ ¬ Q G p z
def Miss (E U : V → Prop) := ∀ z, E z → ¬ U z

def Clean (G : Graph V) (D : V → Prop) (r : V) :=
  (∀ z, D z → G.adj r z → MarkedIn G (fun _ => True) r z) ∧
  (∀ z t, D z → D t → ¬ Triangle G r z t)

/-- The only possible two-root conflict on the base is vw. -/
structure Input (G : Graph V) (D : V → Prop) (p : Roots V) : Prop where
  free : NoFour G (fun _ => True)
  nodup : p.all.Nodup
  out : ∀ i ∈ p.all, ¬D i
  safe : Safe G (fun i => i ∈ p.all)
  yv : G.adj p.y p.v
  lw : G.adj p.l p.w
  clean : ∀ i ∈ p.base, Clean G D i
  cross : ∀ i ∈ p.base, ∀ j ∈ p.base, ∀ z, D z → Triangle G i j z →
    (i = p.v ∧ j = p.w) ∨ (i = p.w ∧ j = p.v)
  common : ∀ z t, D z → D t → Q G p z → Q G p t → ¬G.adj z t
  sides : ∀ r ∈ [p.u,p.x], ∀ z t, D z → D t →
    Side G p r z → Side G p r t → ¬G.adj z t
  marked : ∀ r ∈ [p.u,p.x], ∀ z, D z → H G p z → G.adj r z →
    MarkedIn G (fun _ => True) r z

theorem Input.indH (d : Input G D p) {z t : V} (hz : H G p z) (ht : H G p t) :
    ¬G.adj z t := by
  intro e
  exact d.free p.v p.w z t trivial trivial trivial trivial hz.1 hz.2.1 ht.2.1 hz.2.2 ht.2.2 e

theorem Input.ends (d : Input G D p) {z : V} (dz : D z) (hz : H G p z) :
    ¬G.adj p.y z ∧ ¬G.adj p.l z := by
  have nv : p.y ≠ p.w ∧ p.y ≠ p.v ∧ p.l ≠ p.w ∧ p.l ≠ p.v := by
    have := d.nodup
    simp [Roots.all,Roots.base] at this
    grind
  constructor
  · intro e
    have := d.cross p.y (by simp [Roots.base]) p.v (by simp [Roots.base])
      z dz ⟨d.yv,e,hz.2.1⟩
    grind
  · intro e
    have := d.cross p.l (by simp [Roots.base]) p.w (by simp [Roots.base])
      z dz ⟨d.lw,e,hz.2.2⟩
    grind

private theorem Input.extend (d : Input G D p) {E : V → Prop}
    (ok : SafeIn G D E) {L : List V} (sub : L.Sublist p.all)
    (one : ∀ r ∈ L, Clean G E r)
    (two : ∀ i ∈ L, ∀ j ∈ L, ∀ z, E z → ¬Triangle G i j z) :
    Safe G (fun z => E z ∨ z ∈ L) := by
  have cov : Covers G D (fun i => i ∈ L) (fun _ z => ¬ E z) := by
    refine ⟨⟨fun _ _ => trivial, ?_, ?_⟩, ?_, ?_, ?_⟩
    · exact fun i j hi hj => d.safe.2.1 i j (sub.subset hi) (sub.subset hj)
    · exact fun i j k hi hj hk => d.safe.2.2 i j k (sub.subset hi) (sub.subset hj) (sub.subset hk)
    · exact fun i z hi _ iz nn => (one i hi).1 z (Classical.byContradiction nn) iz
    · intro i z t hi _ _ ht _
      by_cases h : E z
      · exact .inr (fun k => (one i hi).2 z t h k ht)
      · exact .inl h
    · intro i j z hi hj _ ht
      exact .inl (fun h => two i hi j hj z h ht)
  exact restore G D cov ok (fun _ h => h) (fun _ _ _ hz hn => hn hz)

def Pays (G : Graph V) (p : Roots V) (E : V → Prop) (k : Nat) :=
  ∃ l : List V, l.Sublist p.all ∧ k ≤ l.length ∧ Safe G (fun z => E z ∨ z ∈ l)

private theorem baseClean (d : Input G D p) {E : V → Prop}
    (ok : SafeIn G D E) {i : V} (hi : i ∈ p.base) : Clean G E i :=
  ⟨fun z hz => (d.clean i hi).1 z (ok.1 z hz),
   fun z t hz ht => (d.clean i hi).2 z t (ok.1 z hz) (ok.1 t ht)⟩

theorem payBase (d : Input G D p) {E : V → Prop} (ok : SafeIn G D E)
    (h : Miss E (H G p)) {k : Nat} (extra : List V) (sub : extra.Sublist [p.u,p.x])
    (off : ∀ i ∈ extra, ∀ z, E z → ¬G.adj i z)
    (size : k ≤ 4 + extra.length) : Pays G p E k := by
  have incl : (p.base ++ extra).Sublist p.all := (List.Sublist.refl _).append sub
  refine ⟨_,incl,by rw [List.length_append]; exact size, d.extend ok incl ?_ ?_⟩
  · intro i hi
    rcases List.mem_append.mp hi with hb|he
    · exact baseClean d ok hb
    · exact ⟨fun z hz iz => False.elim (off i he z hz iz),
        fun z _ hz _ ht => off i he z hz ht.1⟩
  · intro i hi j hj z hz tr
    rcases List.mem_append.mp hi with bi|ei
    · rcases List.mem_append.mp hj with bj|ej
      · rcases d.cross i bi j bj z (ok.1 _ hz) tr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact h z hz tr
        · exact h z hz ⟨G.symm tr.1,tr.2.2,tr.2.1⟩
      · exact off j ej z hz tr.2.2
    · exact off i ei z hz tr.2.1

/-- Retain one of v,w. In the presence of one extra root, retain an
endpoint it misses. Contacts of that root are allowed only in H. -/
private theorem payThree (d : Input G D p) {E : V → Prop} (ok : SafeIn G D E)
    {k : Nat} (b : V) (hb : b = p.v ∨ b = p.w)
    (L : List V) (sub : L.Sublist [p.u,p.x]) (short : L.length ≤ 1)
    (miss : ∀ r ∈ L, ¬ G.adj r b)
    (only : ∀ r ∈ L, ∀ z, E z → G.adj r z → H G p z)
    (size : k ≤ 3 + L.length) : Pays G p E k := by
  have list : [p.y,p.l,b].Sublist p.base := by
    rcases hb with rfl|rfl
    · exact .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ (.slnil))))
    · exact .cons_cons _ (.cons_cons _ (.cons _ (.cons_cons _ (.slnil))))
  have incl : ([p.y,p.l,b] ++ L).Sublist p.all := list.append sub
  have together : ∀ r ∈ L, ∀ i ∈ [p.y,p.l,b], ∀ z, E z → ¬Triangle G r i z := by
    intro r hr i hi z hz tr
    have m := d.ends (ok.1 _ hz) (only r hr z hz tr.2.1)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact m.1 tr.2.2
    · exact m.2 tr.2.2
    · exact miss r hr tr.1
  refine ⟨_,incl,by rw [List.length_append]; exact size, d.extend ok incl ?_ ?_⟩
  · intro i hi
    rcases List.mem_append.mp hi with bi|ei
    · exact baseClean d ok (list.subset bi)
    · refine ⟨fun z hz e => d.marked i (sub.subset ei) z (ok.1 _ hz) (only i ei z hz e) e, ?_⟩
      exact fun z t hz ht => fun tr => d.indH (only i ei z hz tr.1) (only i ei t ht tr.2.1) tr.2.2
  · intro i hi j hj z hz tr
    rcases List.mem_append.mp hi with bi|ei <;> rcases List.mem_append.mp hj with bj|ej
    · have f := d.cross i (list.subset bi) j (list.subset bj) z (ok.1 _ hz) tr
      have nd := d.nodup
      simp [Roots.all,Roots.base] at nd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at bi bj
      grind
    · exact together j ej i bi z hz ⟨G.symm tr.1,tr.2.2,tr.2.1⟩
    · exact together i ei j bj z hz tr
    · have eq : i = j := by
        cases L with
        | nil => simp at ei
        | cons a tail =>
          cases tail with
          | nil => simp at ei ej; exact ei.trans ej.symm
          | cons => simp at short
      subst j
      exact G.loopless i tr.1

/-- The site group contacts are disjoint on the enlarged exterior D.
A tip of both edges is assigned to H alone. -/
def contacts (G : Graph V) (p : Roots V) (i : Site) (z : V) :=
  (tag i = 1 ∧ Side G p p.u z) ∨ (tag i = 2 ∧ Side G p p.x z) ∨
  (tag i = 3 ∧ H G p z) ∨ (tag i = 4 ∧ Q G p z)

theorem legal (d : Input G D p) : Legal G D net (contacts G p) := by
  refine ⟨tri, ?_, ?_⟩
  · intro i z t dz dt s r
    rcases s with ⟨e,hs⟩|⟨e,hs⟩|⟨e,hs⟩|⟨e,hs⟩
    · exact d.sides _ (by simp) z t dz dt hs (by simpa [contacts,e] using r)
    · exact d.sides _ (by simp) z t dz dt hs (by simpa [contacts,e] using r)
    · exact d.indH hs (show H G p t from by simpa [contacts,e] using r)
    · exact d.common z t dz dt hs (by simpa [contacts,e] using r)
  · intro i j z e _ s r
    have := sep i j e
    simp only [contacts,Side,Q] at s r
    grind

private theorem payH (d : Input G D p) {E : V → Prop}
    (ok : SafeIn G D E) {k : Nat} (small : k ≤ 4)
    (hh : ¬Miss E (H G p)) (q : Miss E (Q G p))
    (r : V) (hr : r ∈ [p.u,p.x]) (s : Miss E (Side G p r)) : Pays G p E k := by
  have sub : [r].Sublist [p.u,p.x] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact .cons_cons _ (.cons _ .slnil)
    · exact .cons _ (.cons_cons _ .slnil)
  have only : ∀ t ∈ [r], ∀ z, E z → G.adj t z → H G p z := by
    intro t ht z hz e
    have : t = r := by simpa using ht
    subst t
    exact Classical.byContradiction (fun nh => s z hz ⟨e,nh,q z hz⟩)
  by_cases rv : G.adj r p.v
  · have rw : ¬G.adj r p.w := by
      intro e
      apply hh
      intro z _ hz
      exact d.safe.2.2 r p.v p.w (List.mem_append.mpr (.inr hr))
        (by simp [Roots.all,Roots.base]) (by simp [Roots.all,Roots.base]) ⟨rv,e,hz.1⟩
    exact payThree d ok p.w (.inr rfl) [r] sub (by simp)
      (by simpa using rw) only small
  · exact payThree d ok p.v (.inl rfl) [r] sub (by simp)
      (by simpa using rv) only small

private theorem three (d : Input G D p) {E : V → Prop} (ok : SafeIn G D E)
    {k : Nat} (b : k ≤ 3) : Pays G p E k :=
  payThree d ok p.v (.inl rfl) [] (by simp) (by simp) (by simp) (by simp) b

theorem pay (d : Input G D p) {E : V → Prop} (ok : SafeIn G D E)
    {b : List Site} (sites : Valid b)
    (avoid : ∀ i z, i ∈ b → E z → ¬contacts G p i z) :
    Pays G p E b.length := by
  have a : ¬Miss E (Side G p p.u) → Avoid b 1 :=
    fun m i hi e => m (fun z hz c => avoid i z hi hz (.inl ⟨e,c⟩))
  have x : ¬Miss E (Side G p p.x) → Avoid b 2 :=
    fun m i hi e => m (fun z hz c => avoid i z hi hz (.inr (.inl ⟨e,c⟩)))
  have h : ¬Miss E (H G p) → Avoid b 3 :=
    fun m i hi e => m (fun z hz c => avoid i z hi hz (.inr (.inr (.inl ⟨e,c⟩))))
  have t : ¬Miss E (Q G p) → Avoid b 4 :=
    fun m i hi e => m (fun z hz c => avoid i z hi hz (.inr (.inr (.inr ⟨e,c⟩))))
  by_cases mh : Miss E (H G p)
  · by_cases mq : Miss E (Q G p)
    · have zero : ∀ r, Miss E (Side G p r) → ∀ z, E z → ¬G.adj r z :=
        fun r m z hz e => m z hz ⟨e,mh z hz,mq z hz⟩
      by_cases ma : Miss E (Side G p p.u)
      · by_cases mb : Miss E (Side G p p.x)
        · exact payBase d ok mh [p.u,p.x] (.refl _) (by simpa using And.intro (zero _ ma) (zero _ mb)) sites.all
        · exact payBase d ok mh [p.u] (.cons_cons _ (.cons _ .slnil))
            (by simpa using zero _ ma) (sites.b (x mb))
      · by_cases mb : Miss E (Side G p p.x)
        · exact payBase d ok mh [p.x] (.cons _ (.cons_cons _ .slnil))
            (by simpa using zero _ mb) (sites.a (a ma))
        · exact payBase d ok mh [] (by simp) (by simp) (sites.ab (a ma) (x mb))
    · exact payBase d ok mh [] (by simp) (by simp) (sites.t (t mq))
  · by_cases mq : Miss E (Q G p)
    · by_cases ma : Miss E (Side G p p.u)
      · exact payH d ok (sites.h (h mh)) mh mq p.u (by simp) ma
      by_cases mb : Miss E (Side G p p.x)
      · exact payH d ok (sites.h (h mh)) mh mq p.x (by simp) mb
      exact three d ok (sites.abh (a ma) (x mb) (h mh))
    · exact three d ok (sites.ht (h mh) (t mq))

abbrev repair (G : Graph V) (p : Roots V) := output G net (contacts G p)

theorem repair_free (d : Input G D p) :
    NoFour (repair G p) (domain D) :=
  no_four G D net _ (legal d)
    (fun a b c e _ _ _ _ => d.free a b c e trivial trivial trivial trivial)

/-- The actual graph retains the original upper bound on safe size. The two lists are the old and
new labels of an arbitrary selection, with marks recomputed on the output. -/
theorem repair_cap (d : Input G D p) {C : Nat}
    (bound : ∀ l : List V, l.Nodup → Safe G (fun z => z ∈ l) → l.length ≤ C)
    (a : List V) (b : List Site) (ha : a.Nodup) (hb : b.Nodup)
    (ok : SafeIn (repair G p) (domain D)
      (parts (fun z => z ∈ a) (fun i => i ∈ b))) :
    a.length + b.length ≤ C := by
  obtain ⟨old,ind,avoid⟩ := project G D net _ (legal d) ok
  obtain ⟨l,sub,len,back⟩ := pay d old (b := b) ⟨hb,ind⟩ avoid
  have nd : (a ++ l).Nodup := by
    apply List.nodup_append.mpr
    exact ⟨ha,d.nodup.sublist sub,fun x hx y hy e =>
      d.out y (sub.subset hy) (e ▸ old.1 x hx)⟩
  have hs : Safe G (fun z => z ∈ a ++ l) := by
    simp only [List.mem_append]
    exact back
  have h := bound _ nd hs
  rw [List.length_append] at h
  omega

/-- All marked pairs come from marks of G inside the exterior. -/
theorem old_marks (d : Input G D p) {a b : Sum V Site}
    (da : domain D a) (db : domain D b)
    (m : MarkedIn (repair G p) (domain D) a b) :
    ∃ x y, a = Sum.inl x ∧ b = Sum.inl y ∧ D x ∧ D y ∧
      MarkedIn G (fun _ => True) x y := by
  obtain ⟨ab,c,dc,ac,bc⟩ := m
  have no := no_site_triangle G D net _ (legal d)
  have sym := @Graph.symm _ (repair G p)
  cases a with
  | inr i => exact False.elim (no i b c db dc ⟨ab,ac,bc⟩)
  | inl x =>
    cases b with
    | inr j => exact False.elim (no j (.inl x) c da dc ⟨sym ab,bc,ac⟩)
    | inl y =>
      cases c with
      | inr k => exact False.elim (no k (.inl x) (.inl y) da db ⟨ac,bc,ab⟩)
      | inl z => exact ⟨x,y,rfl,rfl,da,db,ab,z,trivial,ac,bc⟩

theorem lost_mark (d : Input G D p) :
    MarkedIn G (fun _ => True) p.y p.v ∧ ¬D p.y ∧ ¬D p.v :=
  ⟨d.safe.2.1 _ _ (by simp [Roots.all,Roots.base]) (by simp [Roots.all,Roots.base]) d.yv,
   d.out _ (by simp [Roots.all,Roots.base]), d.out _ (by simp [Roots.all,Roots.base])⟩

#print axioms legal
#print axioms pay
#print axioms repair_free
#print axioms repair_cap
#print axioms old_marks
#print axioms lost_mark
end Erdos151.SixCycle
