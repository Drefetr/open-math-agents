import Order67Reduction

/-! The saturated private triangle forces two distinct contacts at each vertex. -/
namespace Erdos151.Order67.G13
open Finset SimpleGraph
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {B : Finset (Fin 67)}

private theorem insert_if_compatible {n : Nat} {G : SimpleGraph (Fin n)}
    {B : Finset (Fin n)} {v : Fin n} (hB : Safe G B)
    (hbare : ∀ u ∈ B, ¬ Bare G v u)
    (htriangle : ∀ x ∈ B, ∀ y ∈ B,
      ¬ (G.Adj v x ∧ G.Adj v y ∧ G.Adj x y)) : Safe G (insert v B) := by
  constructor
  · rintro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_insert.mp ha with rfl | haB <;>
      rcases mem_insert.mp hb with rfl | hbB <;>
      rcases mem_insert.mp hc with rfl | hcB
    · exact G.irrefl hab
    · exact G.irrefl hab
    · exact G.irrefl hac
    · exact htriangle b hbB c hcB ⟨hab, hac, hbc⟩
    · exact G.irrefl hbc
    · exact htriangle a haB c hcB ⟨hab.symm, hbc, hac⟩
    · exact htriangle a haB b hbB ⟨hac.symm, hbc.symm, hab⟩
    · exact hB.1 a haB b hbB c hcB ⟨hab, hac, hbc⟩
  · intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | haB <;>
      rcases mem_insert.mp hb with rfl | hbB
    · exact G.irrefl hab.1
    · exact hbare b hbB hab
    · apply hbare a haB
      exact ⟨hab.1.symm, fun ⟨w, hwv, hwa⟩ => hab.2 ⟨w, hwa, hwv⟩⟩
    · exact hB.2 a haB b hbB hab

theorem common_of_two_safe_extensions {u w : Fin 67}
    (hc : ∀ T, Safe G T → T.card ≤ 13) (hB : B.card = 12)
    (hu : u ∉ B) (hw : w ∉ B) (huw : u ≠ w)
    (hSu : Safe G (insert u B)) (hSw : Safe G (insert w B))
    (hb : ¬ Bare G w u) : ∃ y ∈ B, G.Adj u y ∧ G.Adj w y := by
  classical
  by_contra h
  have none (z : Fin 67) (hz : z ∈ B) (huz : G.Adj u z) : ¬ G.Adj w z :=
    fun hwz => h ⟨z,hz,huz,hwz⟩
  have hSafe : Safe G (insert w (insert u B)) := by
    apply insert_if_compatible hSu
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hb
      · exact hSw.2 w (mem_insert_self _ _) z (mem_insert_of_mem hz)
    · rintro a ha b hbb ⟨hwa,hwb,hab⟩
      by_cases ea : a = u
      · subst a
        by_cases eb : b = u
        · exact hab.ne eb.symm
        · exact none b ((mem_insert.mp hbb).resolve_left eb) hab hwb
      · have haB : a ∈ B := (mem_insert.mp ha).resolve_left ea
        by_cases eb : b = u
        · subst b
          exact none a haB hab.symm hwa
        · have hbB : b ∈ B := (mem_insert.mp hbb).resolve_left eb
          exact hSw.1 w (mem_insert_self _ _) a (mem_insert_of_mem haB) b (mem_insert_of_mem hbB) ⟨hwa,hwb,hab⟩
  have hwo : w ∉ insert u B := fun hh => (mem_insert.mp hh).elim huw.symm hw
  have bound := hc _ hSafe
  rw [card_insert_of_notMem hwo,card_insert_of_notMem hu,hB] at bound
  omega

theorem saturated_triangle_two_contacts {r u w : Fin 67}
    (hG : G.CliqueFree 4) (hc : ∀ T, Safe G T → T.card ≤ 13) (hB : B.card = 12)
    (hr : r ∉ B) (hu : u ∉ B) (hw : w ∉ B)
    (hSr : Safe G (insert r B)) (hSu : Safe G (insert u B)) (hSw : Safe G (insert w B))
    (hru : G.Adj r u) (hrw : G.Adj r w) (huw : G.Adj u w) :
    2 ≤ (B.filter (G.Adj r)).card := by
  classical
  obtain ⟨a,ha,hra,hua⟩ := common_of_two_safe_extensions hc hB hr hu hru.ne hSr hSu
    (fun hb => hb.2 ⟨w,huw.symm,hrw.symm⟩)
  obtain ⟨b,hb,hrb,hwb⟩ := common_of_two_safe_extensions hc hB hr hw hrw.ne hSr hSw
    (fun hh => hh.2 ⟨u,huw,hru.symm⟩)
  have hab : a ≠ b := by
    rintro rfl
    have tri : G.IsNClique 3 ({r,u,w} : Finset (Fin 67)) := G.is3Clique_triple_iff.mpr ⟨hru,hrw,huw⟩
    apply hG _ (tri.insert (a := a) ?_)
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hra.symm
    · exact hua.symm
    · exact hwb.symm
  have hSub : ({a,b} : Finset (Fin 67)) ⊆ B.filter (G.Adj r) := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_filter.mpr ⟨ha,hra⟩
    · exact mem_filter.mpr ⟨hb,hrb⟩
  simpa [hab] using card_le_card hSub

#print axioms common_of_two_safe_extensions
#print axioms saturated_triangle_two_contacts
end Erdos151.Order67.G13