import ContactCaps
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

noncomputable section
namespace Contact
open Finset MeasureTheory Metric
open scoped Classical

theorem integral_contacts_patch_caps_lower {m : ℕ} (s : Finset (Pt (m+1)))
    (R : ℝ) (hR : 0 < R) :
    (volume.real (ball (0 : Pt (m+1)) R) - kappa m * R^m) * contacts s ≤
      ∫ z, contacts (patch s z R) ∂(volume : Measure (Pt (m+1))) := by
  let q : ℝ := volume.real (ball (0 : Pt (m+1)) R) - kappa m * R^m
  have heach (x y : Pt (m+1)) :
      q * bond x y ≤ bond x y * volume.real (ball x R ∩ ball y R) := by
    by_cases hxy : dist x y = 1
    · simpa [q, bond, hxy] using overlap_caps x y R hR hxy
    · simp [bond, hxy]
  have hsum : (∑ x ∈ s, ∑ y ∈ s, q * bond x y) ≤
      (∑ x ∈ s, ∑ y ∈ s, bond x y * volume.real (ball x R ∩ ball y R)) := by
    apply Finset.sum_le_sum
    intro x _
    exact Finset.sum_le_sum (fun y _ => heach x y)
  calc
    q * contacts s = (∑ x ∈ s, ∑ y ∈ s, q * bond x y) / 2 := by
      simp only [contacts, degree]
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.mul_sum s (fun y => bond x y) q
    _ ≤ (∑ x ∈ s, ∑ y ∈ s,
        bond x y * volume.real (ball x R ∩ ball y R)) / 2 := by
          exact div_le_div_of_nonneg_right hsum (by norm_num)
    _ = ∫ z, contacts (patch s z R) ∂(volume : Measure (Pt (m+1))) :=
      (integral_contacts_patch s R).symm

theorem window_caps_ratio {m : ℕ} (s : Finset (Pt (m+1)))
    (hne : s.Nonempty) (R : ℝ) (hR : 0 < R) :
    ∃ z : Pt (m+1), (patch s z R).Nonempty ∧
      ((volume.real (ball (0 : Pt (m+1)) R) - kappa m * R^m) /
        volume.real (ball (0 : Pt (m+1)) R)) * density s ≤
        density (patch s z R) := by
  let V : ℝ := volume.real (ball (0 : Pt (m+1)) R)
  let C : ℝ := kappa m * R^m
  let f : ℝ := (V-C)/V
  change ∃ z : Pt (m+1), (patch s z R).Nonempty ∧
    f * density s ≤ density (patch s z R)
  let ws : Finset (Finset (Pt (m+1))) :=
    s.powerset.filter (fun t => t.Nonempty ∧ ∃ z, patch s z R = t)
  obtain ⟨x, hx⟩ := hne
  have hxwin : (patch s x R).Nonempty := by
    refine ⟨x, ?_⟩
    simp [patch, hx, hR]
  have hws : ws.Nonempty := by
    refine ⟨patch s x R, ?_⟩
    simp only [ws, mem_filter, mem_powerset]
    exact ⟨patch_subset s x R, hxwin, x, rfl⟩
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image ws density hws
  have htw : t.Nonempty ∧ ∃ z, patch s z R = t := (mem_filter.mp ht).2
  obtain ⟨htne, z, hzt⟩ := htw
  have hpoint (w : Pt (m+1)) :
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
  have hint : (∫ w, contacts (patch s w R) ∂(volume : Measure (Pt (m+1)))) ≤
      density t * (∫ w, ((patch s w R).card : ℝ)
        ∂(volume : Measure (Pt (m+1)))) := by
    calc
      _ ≤ ∫ w, density t * ((patch s w R).card : ℝ)
          ∂(volume : Measure (Pt (m+1))) := by
        exact integral_mono (contacts_patch_integrable s R)
          ((card_patch_integrable s R).const_mul (density t)) hpoint
      _ = _ := integral_const_mul (density t) _
  have hV : 0 < V := by
    dsimp [V]
    exact ENNReal.toReal_pos_iff.mpr
      ⟨Metric.measure_ball_pos volume (0 : Pt (m+1)) hR, measure_ball_lt_top⟩
  have hagg : f * V * contacts s ≤ density t * ((s.card : ℝ) * V) := by
    calc
      _ = (V-C) * contacts s := by
        dsimp [f]
        field_simp
      _ ≤ ∫ w, contacts (patch s w R) ∂(volume : Measure (Pt (m+1))) :=
        integral_contacts_patch_caps_lower s R hR
      _ ≤ density t * (∫ w, ((patch s w R).card : ℝ)
          ∂(volume : Measure (Pt (m+1)))) := hint
      _ = _ := by rw [integral_card_patch]
  have hcancel : f * contacts s ≤ density t * (s.card : ℝ) := by
    apply (mul_le_mul_iff_of_pos_right hV).mp
    calc
      (f * contacts s) * V = f * V * contacts s := by ring
      _ ≤ density t * ((s.card : ℝ) * V) := hagg
      _ = (density t * (s.card : ℝ)) * V := by ring
  have hcard : (0 : ℝ) < (s.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨x, hx⟩)
  have hfinal : f * density s ≤ density t := by
    apply (mul_le_mul_iff_of_pos_right hcard).mp
    calc
      f * density s * (s.card : ℝ) = f * contacts s := by
        rw [density, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hcard)]
      _ ≤ density t * (s.card : ℝ) := hcancel
  refine ⟨z, ?_, ?_⟩
  · simpa [hzt] using htne
  · simpa [hzt] using hfinal

private theorem kappa_pos (d : ℕ) : 0 < kappa d := by
  unfold kappa
  exact ENNReal.toReal_pos_iff.mpr
    ⟨Metric.measure_ball_pos volume (0 : Pt d) (by norm_num), measure_ball_lt_top⟩

private theorem cap_factor_eq {m : ℕ} (R : ℝ) (hR : 0 < R) :
    (volume.real (ball (0 : Pt (m+1)) R) - kappa m * R^m) /
      volume.real (ball (0 : Pt (m+1)) R) =
      1 - kappa m / (kappa (m+1) * R) := by
  rw [ball_scale R hR, pow_succ]
  have hk : kappa (m+1) ≠ 0 := ne_of_gt (kappa_pos (m+1))
  have hr : R ≠ 0 := ne_of_gt hR
  have hrm : R^m ≠ 0 := pow_ne_zero _ hr
  field_simp

theorem window_caps {m : ℕ} (s : Finset (Pt (m+1)))
    (hne : s.Nonempty) (R : ℝ) (hR : 0 < R) :
    ∃ z : Pt (m+1), (patch s z R).Nonempty ∧
      (1 - kappa m / (kappa (m+1) * R)) * density s ≤
        density (patch s z R) := by
  obtain ⟨z, hz, hi⟩ := window_caps_ratio s hne R hR
  refine ⟨z, hz, ?_⟩
  simpa only [cap_factor_eq R hR] using hi

end Contact
