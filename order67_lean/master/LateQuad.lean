import order67_lean.master.LateMatching
import order67_lean.master.LateSaturate

/-! Project to the two omitted vertices and a common thirteen-position
core. Bare edges are retained in the degree bounds but disallowed in
every triangle test. -/
namespace Erdos151.Order67.Master.Region14.Quad
open Reduction Exterior41 Weighted27 Weighted27.Region

abbrev Pt := Fin 15
abbrev Part := Pt → Prop
abbrev Net := Graph Pt

structure Ends where
  x : Pt
  y : Pt
  z : Pt
  w : Pt
  xy : x ≠ y
  zw : z ≠ w
  xz : x ≠ z
  xw : x ≠ w
  yz : y ≠ z
  yw : y ≠ w

def Clear (e : Ends) (S : Part) :=
  (S e.x → ¬ S e.y) ∧ (S e.z → ¬ S e.w)

def TF (H : Net) (S : Part) := ∀ i j k, S i → S j → S k → ¬ Tri H i j k

def Cap (e : Ends) (H : Net) := ∀ S, Clear e S → TF H S → count S ≤ 7

structure Real (e : Ends) (H : Net) : Prop where
  ax : H.adj e.x e.y
  az : H.adj e.z e.w
  bx : ¬ Common H e.x e.y
  bz : ¬ Common H e.z e.w
  k : K4Free H
  limit : ∀ i, count (H.adj i) ≤ 7
  cap : Cap e H

variable {G : Host} {Z : Set67} {x y z w : V} {a : Indexing 15 Z}

theorem nodup (b : JointlyBare G Z x y) : x ≠ y := fun h => G.loopless _ (h ▸ b.2.2.1)

theorem clears (b : Double G Z x y z w) {U : Set67} (sub : ∀ i, U i → Z i)
    (f : U x → ¬ U y) (g : U z → ¬ U w) : BareFree G U := by
  have cut {i j} (p : Projection G Z i j) (ni : ¬ U i) (nj : ¬ U j) :
      BareFree G U := by
    have inc (v) (h : U v) : two Z i j v :=
      ⟨⟨sub v h,fun d => ni (d ▸ h)⟩,fun d => nj (d ▸ h)⟩
    exact fun _ _ t u => p.clean _ _ (inc _ t) (inc _ u)
  by_cases u : U x
  · by_cases v : U z
    · exact cut b.yw (f u) (g v)
    exact cut b.yz (f u) v
  by_cases v : U z
  · exact cut b.xw u (g v)
  exact cut b.xz u v

theorem image_iff {S : Part} {i : Pt} : a.image S (a.f i) ↔ S i := by
  constructor
  · rintro ⟨j,m,eq⟩
    exact a.inj j i eq ▸ m
  exact fun s => ⟨_,s,rfl⟩

theorem model (k : K4Free G) (b : Double G Z x y z w) : ∃ e H, Real e H := by
  obtain ⟨a⟩ := indexing b.size
  obtain ⟨i,rfl⟩ := (a.ran x).mp b.left.1
  obtain ⟨j,rfl⟩ := (a.ran y).mp b.left.2.1
  obtain ⟨l,rfl⟩ := (a.ran z).mp b.right.1
  obtain ⟨m,rfl⟩ := (a.ran w).mp b.right.2.1
  let e : Ends := ⟨i,j,l,m,fun d => nodup b.left (congrArg a.f d),
    fun d => nodup b.right (congrArg a.f d),fun d => b.apart.1 (congrArg a.f d),
    fun d => b.apart.2.1 (congrArg a.f d),fun d => b.apart.2.2.1 (congrArg a.f d),
    fun d => b.apart.2.2.2 (congrArg a.f d)⟩
  have inc (S : Part) (v) (h : a.image S v) : Z v := by
    obtain ⟨t,_,rfl⟩ := h
    exact (a.ran _).mpr ⟨t,rfl⟩
  refine ⟨e,a.graph G,b.left.2.2.1,b.right.2.2.1,?_,?_,a.k4 k,?_,?_⟩
  · rintro ⟨t,ti,tj⟩
    exact b.left.2.2.2 ⟨a.f t,ti,tj⟩
  · rintro ⟨t,tl,tm⟩
    exact b.right.2.2.2 ⟨a.f t,tl,tm⟩
  · intro t
    rw [← a.image_count]
    apply Nat.le_trans _ (positionCap k b.cap (a.f t))
    apply count_mono
    rintro _ ⟨r,f,rfl⟩
    exact ⟨(a.ran _).mpr ⟨r,rfl⟩,f⟩
  intro S c tf
  have no := clears b (inc S) (fun p q => c.1 (image_iff.mp p) (image_iff.mp q))
    (fun p q => c.2 (image_iff.mp p) (image_iff.mp q))
  rw [← a.image_count]
  refine b.cap _ (inc S) ⟨?_,fun _ f _ g => no _ _ f g⟩
  rintro _ ⟨u,p,rfl⟩ _ ⟨v,q,rfl⟩ _ ⟨t,r,rfl⟩
  exact tf u v t p q r

end Erdos151.Order67.Master.Region14.Quad
