import ContactVolWindow
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

noncomputable section
namespace Contact
open Finset MeasureTheory Metric
open scoped Classical ENNReal

theorem ball_card {d : ℕ} (s : Finset (Pt d)) (hs : Sep s)
    (z : Pt d) (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ x ∈ s, dist x z ≤ R) : (s.card : ℝ) ≤ (2*R+1)^d := by
  let K : ENNReal := volume (ball (0 : Pt d) (1/2 : ℝ))
  have hK0 : K ≠ 0 := ne_of_gt (Metric.measure_ball_pos volume (0 : Pt d) (by norm_num))
  have hKtop : K ≠ ⊤ := (measure_ball_lt_top).ne
  have hdj : Set.PairwiseDisjoint (↑s) (fun x : Pt d => ball x (1/2 : ℝ)) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    simpa [← one_div] using hs x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy
  have hu : (⋃ x ∈ s, ball x (1/2 : ℝ)) ⊆ ball z (R + 1/2) := by
    intro p hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨x, hx, hpx⟩ := hp
    simp only [mem_ball] at hpx ⊢
    have := dist_triangle p x z
    linarith [h x hx]
  have hm : (s.card : ENNReal) * K ≤ ENNReal.ofReal ((2*R+1)^d) * K := by
    have hsum : volume (⋃ x ∈ s, ball x (1/2 : ℝ)) = (s.card : ENNReal) * K := by
      rw [MeasureTheory.measure_biUnion_finset hdj (fun _ _ => measurableSet_ball)]
      simp [K, Measure.addHaar_ball_center]
    have hbig : volume (ball z (R + 1/2)) = ENNReal.ofReal ((2*R+1)^d) * K := by
      have hp : 0 < 2*R+1 := by linarith
      have heq : (2*R+1)*(1/2:ℝ) = R+1/2 := by ring
      rw [← heq]
      simpa [K, finrank_euclideanSpace, mul_comm] using
        (Measure.addHaar_ball_mul_of_pos volume z hp (1/2 : ℝ))
    rw [← hsum, ← hbig]
    exact measure_mono hu
  have hc : (s.card : ENNReal) ≤ ENNReal.ofReal ((2*R+1)^d) := by
    apply (ENNReal.mul_le_mul_iff_right hK0 hKtop).mp
    simpa only [mul_comm] using hm
  have hp : 0 ≤ (2*R+1)^d := pow_nonneg (by linarith) _
  exact (ENNReal.ofReal_le_ofReal_iff hp).mp (by simpa using hc)

private theorem window_exists_gt {d : ℕ} (s : Finset (Pt d))
    (hne : s.Nonempty) (R : ℝ) (hR : 1/2 < R) :
    ∃ z : Pt d, (patch s z R).Nonempty ∧
      ((R-1/2)/R)^d * density s ≤ density (patch s z R) := by
  let ws : Finset (Finset (Pt d)) :=
    s.powerset.filter (fun t => t.Nonempty ∧ ∃ z, patch s z R = t)
  obtain ⟨x, hx⟩ := hne
  have hxwin : (patch s x R).Nonempty := by
    refine ⟨x, ?_⟩
    simp [patch, hx, show 0 < R by linarith]
  have hws : ws.Nonempty := by
    refine ⟨patch s x R, ?_⟩
    simp only [ws, mem_filter, mem_powerset]
    exact ⟨patch_subset s x R, hxwin, x, rfl⟩
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image ws density hws
  have htw : t.Nonempty ∧ ∃ z, patch s z R = t :=
    (mem_filter.mp ht).2
  obtain ⟨htne, z, hzt⟩ := htw
  have hpoint (w : Pt d) :
      contacts (patch s w R) ≤ density t * ((patch s w R).card : ℝ) := by
    by_cases hw : (patch s w R).Nonempty
    · have hmem : patch s w R ∈ ws := by
        simp only [ws, mem_filter, mem_powerset]
        exact ⟨patch_subset s w R, hw, w, rfl⟩
      have hden := hmax _ hmem
      have hc : (0 : ℝ) < ((patch s w R).card : ℝ) := by
        exact_mod_cast hw.card_pos
      exact (div_le_iff₀ hc).mp (by simpa [density] using hden)
    · have he : patch s w R = ∅ := not_nonempty_iff_eq_empty.mp hw
      simp [he]
  have hint : (∫ w, contacts (patch s w R) ∂(volume : Measure (Pt d))) ≤
      density t * (∫ w, ((patch s w R).card : ℝ) ∂(volume : Measure (Pt d))) := by
    calc
      _ ≤ ∫ w, density t * ((patch s w R).card : ℝ) ∂(volume : Measure (Pt d)) := by
        exact integral_mono (contacts_patch_integrable s R)
          ((card_patch_integrable s R).const_mul (density t)) hpoint
      _ = _ := integral_const_mul (density t) _
  have hV : 0 < volume.real (ball (0 : Pt d) R) := by
    exact ENNReal.toReal_pos_iff.mpr
      ⟨Metric.measure_ball_pos volume (0 : Pt d) (by linarith), measure_ball_lt_top⟩
  have hagg : ((R-1/2)/R)^d * volume.real (ball (0 : Pt d) R) * contacts s ≤
      density t * ((s.card : ℝ) * volume.real (ball (0 : Pt d) R)) := by
    calc
      _ ≤ ∫ w, contacts (patch s w R) ∂(volume : Measure (Pt d)) :=
        integral_contacts_patch_lower s R hR
      _ ≤ density t * (∫ w, ((patch s w R).card : ℝ)
          ∂(volume : Measure (Pt d))) := hint
      _ = _ := by rw [integral_card_patch]
  have hcancel : ((R-1/2)/R)^d * contacts s ≤ density t * (s.card : ℝ) := by
    apply (mul_le_mul_iff_of_pos_right hV).mp
    calc
      (((R-1/2)/R)^d * contacts s) * volume.real (ball (0 : Pt d) R) =
          ((R-1/2)/R)^d * volume.real (ball (0 : Pt d) R) * contacts s := by ring
      _ ≤ density t * ((s.card : ℝ) * volume.real (ball (0 : Pt d) R)) := hagg
      _ = (density t * (s.card : ℝ)) * volume.real (ball (0 : Pt d) R) := by ring
  have hcard : (0 : ℝ) < (s.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨x, hx⟩)
  have hfinal : ((R-1/2)/R)^d * density s ≤ density t := by
    apply (mul_le_mul_iff_of_pos_right hcard).mp
    calc
      ((R-1/2)/R)^d * density s * (s.card : ℝ) =
          ((R-1/2)/R)^d * contacts s := by
            rw [density, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hcard)]
      _ ≤ density t * (s.card : ℝ) := hcancel
  refine ⟨z, ?_, ?_⟩
  · simpa [hzt] using htne
  · simpa [hzt] using hfinal

theorem window_exists {d : ℕ} (s : Finset (Pt d)) (hs : Sep s)
    (hne : s.Nonempty) (R : ℝ) (hR : 1/2 ≤ R) :
    ∃ z : Pt d, (patch s z R).Nonempty ∧
      ((R-1/2)/R)^d * density s ≤ density (patch s z R) := by
  rcases hR.eq_or_lt with heq | hgt
  · obtain ⟨x, hx⟩ := hne
    have hp : (patch s x R).Nonempty := by
      refine ⟨x, ?_⟩
      simp [patch, hx, show 0 < R by linarith]
    refine ⟨x, hp, ?_⟩
    cases d with
    | zero =>
        have hsingle : s = {x} := by
          ext y
          constructor
          · intro hy
            have hyx : y = x := Subsingleton.elim _ _
            simp [hyx]
          · intro hy
            have hyx : y = x := by simpa using hy
            simpa [hyx] using hx
        have hz : density s = 0 := by simp [hsingle, density]
        rw [hz, mul_zero]
        exact density_nonneg _
    | succ d =>
        have hq : (R-1/2)/R = 0 := by rw [← heq]; norm_num
        rw [hq]
        simpa using density_nonneg (patch s x R)
  · exact window_exists_gt s hne R hgt

end Contact
