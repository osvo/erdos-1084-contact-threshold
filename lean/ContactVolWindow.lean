import ContactBasic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic

noncomputable section
namespace Contact
open Finset MeasureTheory Metric
open scoped Classical

private def hit {d : ℕ} (x : Pt d) (R : ℝ) (z : Pt d) : ℝ :=
  (ball x R).indicator (fun _ => 1) z

private theorem hit_eq {d : ℕ} (x z : Pt d) (R : ℝ) :
    hit x R z = if dist x z < R then 1 else 0 := by
  simp [hit, Set.indicator, mem_ball, dist_comm]

private theorem card_patch_sum {d : ℕ} (s : Finset (Pt d)) (z : Pt d) (R : ℝ) :
    ((patch s z R).card : ℝ) = ∑ x ∈ s, hit x R z := by
  calc
    ((patch s z R).card : ℝ) = ∑ x ∈ patch s z R, (1 : ℝ) := by simp
    _ = ∑ x ∈ s, if dist x z < R then (1 : ℝ) else 0 := by
      simp only [patch, Finset.sum_filter]
    _ = ∑ x ∈ s, hit x R z := by simp only [hit_eq]

private theorem hit_integrable {d : ℕ} (x : Pt d) (R : ℝ) :
    Integrable (hit x R) (volume : Measure (Pt d)) := by
  apply (integrable_indicator_iff measurableSet_ball).2
  exact integrableOn_const (measure_ball_lt_top.ne)

theorem card_patch_integrable {d : ℕ} (s : Finset (Pt d)) (R : ℝ) :
    Integrable (fun z => ((patch s z R).card : ℝ)) (volume : Measure (Pt d)) := by
  have heq : (fun z => ((patch s z R).card : ℝ)) =
      (fun z => ∑ x ∈ s, hit x R z) := funext (fun z => card_patch_sum s z R)
  rw [heq]
  exact integrable_finsetSum s (fun x _ => hit_integrable x R)

theorem integral_card_patch {d : ℕ} (s : Finset (Pt d)) (R : ℝ) :
    ∫ z, ((patch s z R).card : ℝ) ∂(volume : Measure (Pt d)) =
      (s.card : ℝ) * (volume.real (ball (0 : Pt d) R)) := by
  simp_rw [card_patch_sum]
  rw [integral_finsetSum s (fun x _ => hit_integrable x R)]
  calc
    (∑ x ∈ s, ∫ z, hit x R z ∂(volume : Measure (Pt d))) =
        ∑ x ∈ s, volume.real (ball x R) := by
          apply Finset.sum_congr rfl
          intro x _
          exact integral_indicator_one measurableSet_ball
    _ = ∑ x ∈ s, volume.real (ball (0 : Pt d) R) := by
          apply Finset.sum_congr rfl
          intro x _
          exact Measure.addHaar_real_ball_center volume x R
    _ = _ := by simp

private def pairHit {d : ℕ} (x y : Pt d) (R : ℝ) (z : Pt d) : ℝ :=
  (ball x R ∩ ball y R).indicator (fun _ => bond x y) z

private theorem pairHit_eq {d : ℕ} (x y z : Pt d) (R : ℝ) :
    pairHit x y R z = if dist x z < R ∧ dist y z < R then bond x y else 0 := by
  simp [pairHit, Set.indicator, Set.mem_inter_iff, mem_ball, dist_comm]

private theorem contacts_patch_sum {d : ℕ} (s : Finset (Pt d)) (z : Pt d) (R : ℝ) :
    contacts (patch s z R) =
      (∑ x ∈ s, ∑ y ∈ s, pairHit x y R z) / 2 := by
  calc
    contacts (patch s z R) =
        (∑ x ∈ patch s z R, ∑ y ∈ patch s z R, bond x y) / 2 := rfl
    _ = (∑ x ∈ s, if dist x z < R then
        (∑ y ∈ s, if dist y z < R then bond x y else 0) else 0) / 2 := by
          simp only [patch, Finset.sum_filter]
    _ = (∑ x ∈ s, ∑ y ∈ s, pairHit x y R z) / 2 := by
          congr 1
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : dist x z < R
          · simp [hx, pairHit_eq]
          · simp [hx, pairHit_eq]

private theorem pairHit_integrable {d : ℕ} (x y : Pt d) (R : ℝ) :
    Integrable (pairHit x y R) (volume : Measure (Pt d)) := by
  apply (integrable_indicator_iff (measurableSet_ball.inter measurableSet_ball)).2
  exact integrableOn_const
    (((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne) (by simp)

theorem contacts_patch_integrable {d : ℕ} (s : Finset (Pt d)) (R : ℝ) :
    Integrable (fun z => contacts (patch s z R)) (volume : Measure (Pt d)) := by
  have heq : (fun z => contacts (patch s z R)) =
      (fun z => (∑ x ∈ s, ∑ y ∈ s, pairHit x y R z) / 2) :=
    funext (fun z => contacts_patch_sum s z R)
  rw [heq]
  apply Integrable.div_const
  exact integrable_finsetSum s (fun x _ =>
    integrable_finsetSum s (fun y _ => pairHit_integrable x y R))

theorem integral_contacts_patch {d : ℕ} (s : Finset (Pt d)) (R : ℝ) :
    ∫ z, contacts (patch s z R) ∂(volume : Measure (Pt d)) =
      (∑ x ∈ s, ∑ y ∈ s, bond x y *
        (volume.real (ball x R ∩ ball y R))) / 2 := by
  simp_rw [contacts_patch_sum]
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, integral_finsetSum s (fun x _ =>
    integrable_finsetSum s (fun y _ => pairHit_integrable x y R))]
  simp_rw [integral_finsetSum s (fun y _ => pairHit_integrable _ y R)]
  simp_rw [show ∀ x y : Pt d,
      (∫ z, pairHit x y R z ∂(volume : Measure (Pt d))) =
       bond x y * volume.real (ball x R ∩ ball y R) from by
         intro x y
         simpa [pairHit, mul_comm] using
           (integral_indicator_const (μ := (volume : Measure (Pt d)))
             (bond x y) (measurableSet_ball.inter measurableSet_ball))]

private theorem overlap_lower {d : ℕ} (x y : Pt d) (R : ℝ)
    (hR : 1/2 < R) (hxy : dist x y = 1) :
    ((R-1/2)/R)^d * volume.real (ball (0 : Pt d) R) ≤
      volume.real (ball x R ∩ ball y R) := by
  let m : Pt d := midpoint ℝ x y
  have hmx : dist m x = 1/2 := by
    simp [m, dist_midpoint_left, hxy]
  have hmy : dist m y = 1/2 := by
    simp [m, dist_midpoint_right, hxy]
  have hsub : ball m (R-1/2) ⊆ ball x R ∩ ball y R := by
    intro z hz
    simp only [Set.mem_inter_iff, mem_ball] at hz ⊢
    constructor
    · have := dist_triangle z m x
      linarith
    · have := dist_triangle z m y
      linarith
  have hfrac : 0 < (R-1/2)/R := div_pos (by linarith) (by linarith)
  have hmul : ((R-1/2)/R)*R = R-1/2 := by
    field_simp
  have hball : volume.real (ball m (R-1/2)) =
      ((R-1/2)/R)^d * volume.real (ball (0 : Pt d) R) := by
    conv_lhs => rw [← hmul]
    simp only [measureReal_def, Measure.addHaar_ball_mul_of_pos volume m hfrac R,
      ENNReal.toReal_mul, finrank_euclideanSpace, Fintype.card_fin,
      ENNReal.toReal_ofReal (pow_nonneg hfrac.le _)]
  rw [← hball]
  exact measureReal_mono hsub
    ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne

theorem integral_contacts_patch_lower {d : ℕ} (s : Finset (Pt d)) (R : ℝ)
    (hR : 1/2 < R) :
    ((R-1/2)/R)^d * volume.real (ball (0 : Pt d) R) * contacts s ≤
      ∫ z, contacts (patch s z R) ∂(volume : Measure (Pt d)) := by
  let q : ℝ := ((R-1/2)/R)^d * volume.real (ball (0 : Pt d) R)
  have heach (x y : Pt d) :
      q * bond x y ≤ bond x y * volume.real (ball x R ∩ ball y R) := by
    by_cases hxy : dist x y = 1
    · simpa [q, bond, hxy] using overlap_lower x y R hR hxy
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
    _ = ∫ z, contacts (patch s z R) ∂(volume : Measure (Pt d)) :=
      (integral_contacts_patch s R).symm

end Contact
