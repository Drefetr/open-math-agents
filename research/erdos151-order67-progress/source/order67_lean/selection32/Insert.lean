import order67_lean.selection32.Order
import order67_lean.selection32.Single
import order67_lean.selection32.Step

/-! Only chords with an unprocessed common marked neighbour need coverage.
This includes every exterior chord of a mixed triangle. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41
open scoped Classical

variable {G : Host} {Y : Set67} {v : V} {c : Triple} {u : Spokes}

theorem seven_full (k : K4Free G) (cap : Cap G) (hv : highs G v)
    (sub : ∀ y, Y y → outside G y) (seven : count (link G Y v) = 7) :
    degree (marked G) v = 7 ∧ j G v = 7 ∧ ∀ y, (marked G).adj v y → Y y := by
  have a : count (link G Y v) ≤ j G v := count_mono fun y h => ⟨sub y h.1,h.2⟩
  have b : j G v ≤ degree (marked G) v := count_mono fun _ h => h.2
  have d := seven_cap k cap hv
  refine ⟨by omega,by omega,?_⟩
  intro y vy
  apply Classical.byContradiction
  intro no
  have : count (link G Y v) < degree (marked G) v :=
    count_lt (fun _ h => h.2) vy (fun h => no h.1)
  omega

theorem seven_isolated (k : K4Free G) (cap : Cap G) (hv : highs G v)
    (sub : ∀ y, Y y → outside G y) (seven : count (link G Y v) = 7) :
    (∀ y, ¬ Y y → ¬ (marked G).adj v y) ∧
    (∀ y, active G y → ¬ (marked G).adj v y) := by
  have full := (seven_full k cap hv sub seven).2.2
  exact ⟨fun y later e => later (full y e),fun y a e => sub y (full y e) a⟩

def put (c : Triple) (v : V) (u : Spokes) : Triple :=
  fun i x y => if x = v then u i y else if y = v then u i x else c i x y

def addVertex (Y : Set67) (v : V) : Set67 := fun x => x = v ∨ Y x

theorem put_old (fresh : ¬ Y v) (x y : V) (hx : Y x) (hy : Y y) (i) :
    put c v u i x y = c i x y := by
  simp [put,show x ≠ v from fun h => fresh (h ▸ hx),show y ≠ v from fun h => fresh (h ▸ hy)]

theorem put_good (good : Admissible G Y c) (legal : Legal G (link G Y v) c u)
    (fresh : ¬ Y v) : Admissible G (addVertex Y v) (put c v u) := by
  intro i
  have sym (x y) : put c v u i x y = put c v u i y x := by
    by_cases a : x = v <;> by_cases b : y = v <;> simp [put,a,b,(good i).1]
  let H := inherited G (addVertex Y v)
  have atV (x y) (vx : H.adj v x) (xy : H.adj x y) (yv : H.adj y v) :
      ¬ (put c v u i v x = put c v u i x y ∧ put c v u i x y = put c v u i y v) := by
    have nx : x ≠ v := fun e => H.loopless v (e ▸ vx)
    have ny : y ≠ v := fun e => H.loopless v (e ▸ yv)
    have lx : link G Y v x := ⟨vx.2.2.resolve_left nx,vx.1⟩
    have ly : link G Y v y := ⟨yv.2.1.resolve_left ny,(marked G).symm yv.1⟩
    simpa [put,nx,ny] using legal i x y lx ly xy.1.1
  refine ⟨sym,?_⟩
  rintro x y z xy yz zx ⟨a,b⟩
  rcases xy.2.1 with rfl|hx
  · exact atV _ _ xy yz zx ⟨a,b⟩
  rcases yz.2.1 with rfl|hy
  · exact atV _ _ yz zx xy ⟨b,(a.trans b).symm⟩
  rcases zx.2.1 with rfl|hz
  · exact atV _ _ zx xy yz ⟨(a.trans b).symm,a⟩
  rw [put_old fresh _ _ hx hy,put_old fresh _ _ hy hz] at a
  rw [put_old fresh _ _ hy hz,put_old fresh _ _ hz hx] at b
  exact (good i).2 x y z ⟨xy.1,hx,hy⟩ ⟨yz.1,hy,hz⟩ ⟨zx.1,hz,hx⟩ ⟨a,b⟩

theorem put_needed (k : K4Free G) (cap : Cap G) (hv : highs G v)
    (fresh : ¬ Y v) (old : Needed G Y c)
    (spread : count (link G Y v) ≤ 6 → Spread (link G Y v) u) :
    Needed G (addVertex Y v) (put c v u) := by
  intro t no x y edge tx ty
  have later : ¬ Y t := fun a => no (.inr a)
  have small (e : (marked G).adj t v) : count (link G Y v) ≤ 6 := by
    have h : count (link G Y v) < degree (marked G) v :=
      count_lt (fun _ a => a.2) ((marked G).symm e) (fun a => later a.1)
    have := seven_cap k cap hv
    omega
  rcases edge.2.1 with rfl|hx
  · have ne : y ≠ x := fun h => G.loopless x (h ▸ edge.1.1)
    obtain ⟨i,hi⟩ := spread (small tx) y ⟨edge.2.2.resolve_left ne,edge.1⟩
    exact ⟨i,by simp [put,hi]⟩
  rcases edge.2.2 with rfl|hy
  · have ne : x ≠ y := fun h => fresh (h ▸ hx)
    obtain ⟨i,hi⟩ := spread (small ty) x ⟨hx,(marked G).symm edge.1⟩
    exact ⟨i,by simp [put,ne,hi]⟩
  obtain ⟨i,hi⟩ := old t later x y ⟨edge.1,hx,hy⟩ tx ty
  exact ⟨i,(put_old fresh _ _ hx hy i).trans hi⟩

theorem link_chord {x y} (hx : link G Y v x) (hy : link G Y v y) (e : G.adj x y) :
    (inherited G Y).adj x y := ⟨⟨e,v,hx.2.1,hy.2.1⟩,hx.1,hy.1⟩

theorem link_tf (k : K4Free G) : WitnessCore.TriangleFreeOn G (link G Y v) :=
  fun x y z hx hy hz => k v x y z hx.2.1 hy.2.1 hz.2.1

def SmallCover (G : Host) : Prop :=
  ∀ (L : Set67) (c : Triple), WitnessCore.TriangleFreeOn G L →
    count L ≤ 6 → (∀ i x y, c i x y = c i y x) →
    (∀ x y, L x → L y → G.adj x y → Covered c x y) →
    ∃ u, Legal G L c u ∧ Spread L u ∧ copies L u ≤ count L + q (count L)

/-- A single starting triple must work for all links contained in I. -/
def Bonus (G : Host) (i0 : Nat) (c : Triple) : Prop :=
  ∀ L : Set67, (∀ x, L x → inactive G x) →
    (∀ x y, L x → L y → G.adj x y → (marked G).adj x y) →
    WitnessCore.TriangleFreeOn G L → count L ≤ 7 → (i0 ≤ 6 ∨ count L = 7) →
    ∃ u, Legal G L c u ∧ (count L ≤ 6 → Spread L u) ∧
      copies L u ≤ count L + qStep i0 (count L) (count L)

theorem regular_step (k : K4Free G) (cap : Cap G) (small : SmallCover G)
    (hv : highs G v) (fresh : ¬ Y v) (good : Admissible G Y c) (need : Needed G Y c) :
    ∃ u, Legal G (link G Y v) c u ∧
      (count (link G Y v) ≤ 6 → Spread (link G Y v) u) ∧
      copies (link G Y v) u ≤ count (link G Y v) + q (count (link G Y v)) := by
  have d : count (link G Y v) ≤ 7 :=
    Nat.le_trans (count_mono (fun _ h => h.2)) (seven_cap k cap hv)
  by_cases few : count (link G Y v) ≤ 6
  · obtain ⟨u,a,b,e⟩ := small _ c (link_tf k) few (fun i => (good i).1)
      (fun x y hx hy xy => need v fresh x y (link_chord hx hy xy) hx.2 hy.2)
    exact ⟨u,a,fun _ => b,e⟩
  have seven : count (link G Y v) = 7 := by omega
  obtain ⟨u,a,b⟩ := seven_extension (link_tf k) d c (fun i => (good i).1)
  exact ⟨u,a,fun h => (few h).elim,by rw [seven]; exact b⟩

end Erdos151.Order67.Selection32
