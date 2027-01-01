import ContactBulk

/-!
# A rational bounded-window formula for the asymptotic coefficient

The test is specified by existential geometry. Effectivity by elimination
over real closed fields is explained separately in the manuscript.
-/

noncomputable section
namespace Contact
open Finset
open scoped Classical
variable {d k : ℕ}

def admissible (d k : ℕ) (p : ℕ × ℕ) : Prop :=
  ∃ (s : Finset (Pt d)) (z : Pt d), Sep s ∧
    (∀ x ∈ s, dist x z ≤ (k : ℝ) / 2) ∧ s.card = p.1 ∧ arcs s = p.2

def catalog (d k : ℕ) : Finset (ℕ × ℕ) :=
  let b := (k+1)^d
  ((range (b+1)) ×ˢ (range (b*b+1))).filter (admissible d k)

theorem mem_catalog (p : ℕ × ℕ) : p ∈ catalog d k ↔ admissible d k p := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨s,z,hs,hz,hc,he⟩ := h
  have hb := ball_card s hs z (k/2) (by positivity) hz
  rw [show 2*((k:ℝ)/2)+1 = (k:ℝ)+1 by ring] at hb
  have hm : s.card ≤ (k+1)^d := by exact_mod_cast hb
  simp only [mem_product, mem_range, Nat.lt_succ_iff, ← hc, ← he]
  exact ⟨hm,(arcs_le s).trans (Nat.mul_le_mul hm hm)⟩

theorem catalog_nonempty (d k : ℕ) : (catalog d k).Nonempty := by
  exact ⟨(0,0), (mem_catalog _).mpr ⟨∅, 0, sep_empty d, by simp, rfl, by simp [arcs]⟩⟩

def value (p : ℕ × ℕ) : ℚ := (p.2 : ℚ) / 2 / p.1

def program (d k : ℕ) : ℚ :=
  ((catalog d k).image value).max' ((catalog_nonempty d k).image value)

theorem value_density (s : Finset (Pt d)) :
    (value (s.card,arcs s) : ℝ) = density s := by
  simp [value, density, contacts_eq]

theorem program_spec (d k : ℕ) :
    ∃ (s : Finset (Pt d)) (z : Pt d), Sep s ∧
    (∀ x ∈ s, dist x z ≤ (k : ℝ) / 2) ∧ density s = (program d k : ℝ) := by
  obtain ⟨⟨m,j⟩,hp,he⟩ := mem_image.mp (show program d k ∈ (catalog d k).image value from
    max'_mem _ _)
  obtain ⟨s,z,hs,hz,hc,hj⟩ := (mem_catalog _).mp hp
  exact ⟨s,z,hs,hz,by rw [← value_density, hc, hj, he]⟩

theorem density_le_program {s : Finset (Pt d)} (hs : Sep s) (z : Pt d)
    (hz : ∀ x ∈ s, dist x z ≤ (k : ℝ) / 2) : density s ≤ (program d k : ℝ) := by
  rw [← value_density]
  have h : (s.card,arcs s) ∈ catalog d k :=
    (mem_catalog _).mpr ⟨s,z,hs,hz,rfl,rfl⟩
  exact_mod_cast (show value (s.card,arcs s) ≤ program d k from
    le_max' _ _ (mem_image_of_mem value h))

theorem program_nonneg (d k : ℕ) : 0 ≤ (program d k : ℝ) := by
  obtain ⟨s,_,_,_,he⟩ := program_spec d k
  rw [← he]
  exact density_nonneg _

theorem program_le (d k : ℕ) : (program d k : ℝ) ≤ optimum d := by
  obtain ⟨s,_,hs,_,he⟩ := program_spec d k
  rw [← he]
  exact density_le hs

theorem program_mono (d : ℕ) : Monotone (fun k => (program d k : ℝ)) := by
  intro j k hj
  obtain ⟨s,z,hs,hz,he⟩ := program_spec d j
  change (program d j : ℝ) ≤ (program d k : ℝ)
  rw [← he]
  exact density_le_program hs z (fun x hx =>
    (hz x hx).trans (div_le_div_of_nonneg_right (by exact_mod_cast hj) (by norm_num)))

end Contact
