import Half178
import Unit178

/-! Transfer the marked-edge cut to weighted joint profiles. The test
    depends only on six sums, even when the tags split a host's weight. -/
open Erdos151.Adaptive Erdos151.Adaptive.Trial

namespace Erdos151.Adaptive.Trial

def EdgeTotals.scale (a : EdgeTotals) (d : ℤ) : EdgeTotals :=
  ⟨d*a.required, d*a.qSum, d*a.bareCross, d*a.marked, d*a.bare, d*a.pairSum⟩

theorem EdgeTotals.fits_scale {d : ℤ} (a : EdgeTotals) (hd : 0 < d) :
    (a.scale d).Fits ↔ a.Fits := by
  have eq : (a.scale d).availableTwice = d * a.availableTwice := by
    simp only [availableTwice,lost,terminalMarked,scale]
    ring
  unfold Fits
  rw [eq,show 2 * (a.scale d).required = d * (2 * a.required) by unfold scale; ring]
  exact mul_le_mul_iff_right₀ hd

/-- Permit any positive common rescaling of the six totals. No matching
    of individual rows, labels or degree pairs is assumed. -/
def EdgeTotals.Realised (a : EdgeTotals) : Prop :=
  ∃ (n s k : ℕ) (t : Trial n) (d e : ℤ), t.Ready s k ∧ 0 < d ∧ 0 < e ∧
    a.scale d = t.edges.scale e

theorem EdgeTotals.Realised.fits {a : EdgeTotals} (h : a.Realised) : a.Fits := by
  obtain ⟨_,_,_,t,_,_,ready,hd,he,eq⟩ := h
  rw [← a.fits_scale hd,eq,t.edges.fits_scale he]
  exact ready.edgeCut

def tagSum (tags : List Tag) : ℤ :=
  (tags.map fun a => (a.count : ℤ) * ((a.left : ℤ) + a.right)).sum

/-- Bare crossing, terminal marked mass, marked crossing, required
    marked edges and twice the available marked edges. -/
def EdgeTotals.report (a : EdgeTotals) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  (a.bareCross, a.terminalMarked, a.lost, a.required, a.availableTwice)

#print axioms EdgeTotals.fits_scale
#print axioms EdgeTotals.Realised.fits
end Erdos151.Adaptive.Trial

set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Erdos151.Cap20.Limit

def jointEdges (L : Profile) (tags : List Tag) : EdgeTotals :=
  edgeTotals (fun f => ws L fun y => if y.gone then f y.x y.e y.B else 0)
    (fun f => ws L fun y => if y.role = Role.stay then f y.x else 0) (tagSum tags)

def jointWithEdges (n : ℕ) (d : ℤ) (L : Profile) (tags : List Tag) : Prop :=
  joint n d L tags ∧ (jointEdges L tags).Fits

instance (n : ℕ) (d : ℤ) (L : Profile) (tags : List Tag) : Decidable (jointWithEdges n d L tags) := by
  unfold jointWithEdges
  infer_instance

theorem edgeCounts20 :
    (jointEdges pairs160 tags160).report = (17,358,171,251,2*247) ∧
    (jointEdges hosts161 tags161).report = (2,370,154,248,2*238) := by decide +kernel

theorem excludedEdges20 :
    ¬ (jointEdges pairs160 tags160).Realised ∧
    ¬ (jointEdges hosts161 tags161).Realised := by
  constructor <;> intro h <;> exact absurd h.fits (by decide +kernel)

#print axioms edgeCounts20
#print axioms excludedEdges20
end Erdos151.Cap20.Limit

namespace Erdos151.Cap21.Limit

def jointEdges (L : Profile) (tags : List Tag) : EdgeTotals :=
  edgeTotals (fun f => ws L fun y => if y.gone then f y.x y.e y.B else 0)
    (fun f => ws L fun y => if y.role = Role.stay then f y.x else 0) (tagSum tags)

def jointWithEdges (n : ℕ) (d : ℤ) (L : Profile) (tags : List Tag) : Prop :=
  joint n d L tags ∧ (jointEdges L tags).Fits

instance (n : ℕ) (d : ℤ) (L : Profile) (tags : List Tag) : Decidable (jointWithEdges n d L tags) := by
  unfold jointWithEdges
  infer_instance

theorem edgeCounts21 :
    (jointEdges pairs173 tags173).report = (4,498,286,342,2*340) ∧
    (jointEdges pairs174 tags174).report = (13,400,311,344,2*379) ∧
    (jointEdges pairs175 tags175).report = (11,450,239,332,2*344) ∧
    (jointEdges hosts176 tags176).report = (24,482,229,329,2*324) ∧
    (jointEdges pairs177 tags177).report = (15,500,202,327,2*313) ∧
    (jointEdges hosts178 tags178).report = (9,1456,554,997,2*949) ∧
    (jointEdges Half178Hosts Half178Tags).report = (4,966,381,667,2*637) ∧
    (jointEdges Unit178Hosts Unit178Tags).report = (0,478,208,330,2*322) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem excludedEdges21 :
    ¬ (jointEdges pairs173 tags173).Realised ∧
    ¬ (jointEdges hosts176 tags176).Realised ∧
    ¬ (jointEdges pairs177 tags177).Realised ∧
    ¬ (jointEdges hosts178 tags178).Realised ∧
    ¬ (jointEdges Half178Hosts Half178Tags).Realised ∧
    ¬ (jointEdges Unit178Hosts Unit178Tags).Realised := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals intro h; exact absurd h.fits (by decide +kernel)

theorem survivingEdges21 :
    jointWithEdges 174 1 pairs174 tags174 ∧ jointWithEdges 175 1 pairs175 tags175 :=
  ⟨⟨joint174,by decide +kernel⟩,⟨joint175,by decide +kernel⟩⟩

#print axioms edgeCounts21
#print axioms excludedEdges21
#print axioms survivingEdges21
end Erdos151.Cap21.Limit
