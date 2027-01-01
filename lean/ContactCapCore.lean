import ContactVolWindow
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

noncomputable section
namespace Contact
open MeasureTheory Metric
open scoped ENNReal

def kappa (d : ℕ) : ℝ := volume.real (ball (0 : Pt d) 1)

theorem ball_scale {d : ℕ} (R : ℝ) (hR : 0 < R) :
    volume.real (ball (0 : Pt d) R) = kappa d * R ^ d := by
  have hm := Measure.addHaar_ball_mul_of_pos volume (0 : Pt d) hR (1 : ℝ)
  simpa [kappa, measureReal_def, finrank_euclideanSpace, mul_comm,
    ENNReal.toReal_ofReal (pow_nonneg hR.le d)] using congrArg ENNReal.toReal hm

private def tail {m : ℕ} (z : Pt (m+1)) : Pt m :=
  WithLp.toLp 2 (fun i : Fin m => z (Fin.castSucc i))

private def height {m : ℕ} (z : Pt (m+1)) : ℝ := z (Fin.last m)

private theorem norm_sq_tail {m : ℕ} (z : Pt (m+1)) :
    ‖z‖ ^ 2 = ‖tail z‖ ^ 2 + (height z) ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc]
  simp [tail, height, Real.norm_eq_abs, sq_abs]

private def coords (m : ℕ) : Pt (m+1) ≃ᵐ ((Fin m → ℝ) × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin (m+1) → ℝ)).symm |>.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) (Fin.last m)).trans
      MeasurableEquiv.prodComm)


private theorem coords_apply {m : ℕ} (z : Pt (m+1)) :
    coords m z = ((fun i => z (Fin.castSucc i)), height z) := by
  ext i
  · simp [coords, MeasurableEquiv.prodComm, Fin.init]
  · simp [coords, MeasurableEquiv.prodComm, height]

private theorem coords_preserving (m : ℕ) :
    MeasurePreserving (coords m) (volume : Measure (Pt (m+1)))
      ((volume : Measure (Fin m → ℝ)).prod volume) := by
  let h1 := PiLp.volume_preserving_ofLp (Fin (m+1))
  let h2 := volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) (Fin.last m)
  let h3 := Measure.measurePreserving_swap
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Fin m → ℝ)))
  simpa only [coords] using h1.trans (h2.trans h3)

def axis (m : ℕ) : Pt (m+1) := PiLp.single 2 (Fin.last m) (1 : ℝ)

private theorem tail_sub_axis {m : ℕ} (z : Pt (m+1)) :
    tail (z - axis m) = tail z := by
  apply PiLp.ext
  intro i
  simp [tail, axis, Fin.castSucc_ne_last]

private theorem height_sub_axis {m : ℕ} (z : Pt (m+1)) :
    height (z - axis m) = height z - 1 := by
  simp [height, axis]

private theorem norm_sq_sub_axis {m : ℕ} (z : Pt (m+1)) :
    ‖z - axis m‖ ^ 2 = ‖tail z‖ ^ 2 + (height z - 1) ^ 2 := by
  simpa [tail_sub_axis, height_sub_axis] using norm_sq_tail (z - axis m)

private def foot {m : ℕ} (R : ℝ) : Set (Fin m → ℝ) :=
  {u | ‖WithLp.toLp 2 u‖ < R}

private def floor {m : ℕ} (R : ℝ) (u : Fin m → ℝ) : ℝ :=
  -Real.sqrt (R^2 - ‖WithLp.toLp 2 u‖^2)

private theorem cap_geometry {m : ℕ} (R : ℝ) (hR : 0 < R) (z : Pt (m+1))
    (hz : z ∈ ball (0 : Pt (m+1)) R)
    (hn : z ∉ closedBall (axis m) R) :
    coords m z ∈ regionBetween (floor R) (fun u => floor R u + 1) (foot R) := by
  have hz0 : ‖z‖ < R := by simpa [mem_ball, dist_eq_norm] using hz
  have hn0 : R < ‖z - axis m‖ := by
    simpa [mem_closedBall, dist_eq_norm] using hn
  have ht : ‖tail z‖ < R := by
    nlinarith [norm_sq_tail z, sq_nonneg (height z), norm_nonneg z, norm_nonneg (tail z)]
  let a : ℝ := Real.sqrt (R^2 - ‖tail z‖^2)
  have htail_sq : ‖tail z‖^2 < R^2 := by
    nlinarith [mul_pos (sub_pos.mpr ht) (by positivity : 0 < R + ‖tail z‖)]
  have ha2 : a^2 = R^2 - ‖tail z‖^2 := Real.sq_sqrt (by linarith)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hsq : (height z)^2 < a^2 := by
    nlinarith [norm_sq_tail z,
      mul_pos (sub_pos.mpr hz0) (by positivity : 0 < R + ‖z‖)]
  have hsq' : a^2 < (height z - 1)^2 := by
    nlinarith [norm_sq_sub_axis z,
      mul_pos (sub_pos.mpr hn0) (by positivity : 0 < R + ‖z - axis m‖)]
  have hlow : -a < height z := by nlinarith
  have hmid : height z < a := by nlinarith
  have hupp : height z < 1 - a := by nlinarith
  rw [coords_apply]
  change (fun i => z (Fin.castSucc i)) ∈ foot R ∧
    floor R (fun i => z (Fin.castSucc i)) < height z ∧
    height z < floor R (fun i => z (Fin.castSucc i)) + 1
  constructor
  · simpa [foot, tail] using ht
  constructor
  · simpa [floor, tail, a] using hlow
  · simp only [floor]
    dsimp [a, tail] at hupp
    linarith

private theorem floor_meas {m : ℕ} (R : ℝ) : Measurable (floor (m := m) R) := by
  unfold floor
  fun_prop

private theorem foot_meas {m : ℕ} (R : ℝ) : MeasurableSet (foot (m := m) R) := by
  have h : MeasurableSet ((fun u : Fin m → ℝ => WithLp.toLp 2 u) ⁻¹' ball (0 : Pt m) R) :=
    measurableSet_ball.preimage (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable
  have he : foot R = (fun u : Fin m → ℝ => WithLp.toLp 2 u) ⁻¹' ball (0 : Pt m) R := by
    ext u
    simp [foot, mem_ball, dist_eq_norm]
  rw [he]
  exact h

private theorem foot_volume {m : ℕ} (R : ℝ) :
    (volume : Measure (Fin m → ℝ)) (foot R) = volume (ball (0 : Pt m) R) := by
  have h := (PiLp.volume_preserving_toLp (Fin m)).measure_preimage
    (show NullMeasurableSet (ball (0 : Pt m) R) volume from measurableSet_ball.nullMeasurableSet)
  have he : foot R = (fun u : Fin m → ℝ => WithLp.toLp 2 u) ⁻¹' ball (0 : Pt m) R := by
    ext u
    simp [foot, mem_ball, dist_eq_norm]
  rw [he]
  exact h

private theorem region_volume {m : ℕ} (R : ℝ) (hR : 0 < R) :
    (volume : Measure (Fin m → ℝ)).prod volume
      (regionBetween (floor R) (fun u => floor R u + 1) (foot R)) =
      ENNReal.ofReal (kappa m * R^m) := by
  have hg : Measurable (fun u : Fin m → ℝ => floor R u + 1) :=
    (floor_meas R).add measurable_const
  rw [volume_regionBetween_eq_lintegral' (floor_meas R) hg (foot_meas R)]
  simp only [Pi.sub_apply, add_sub_cancel_left]
  rw [lintegral_const]
  simp only [ENNReal.ofReal_one, one_mul]
  rw [Measure.restrict_apply_univ]
  rw [foot_volume]
  rw [← ball_scale R hR]
  exact (ENNReal.ofReal_toReal
    (show volume (ball (0 : Pt m) R) ≠ ⊤ from measure_ball_lt_top.ne)).symm

private theorem cap_measure {m : ℕ} (R : ℝ) (hR : 0 < R) :
    volume (ball (0 : Pt (m+1)) R \ closedBall (axis m) R) ≤
      ENNReal.ofReal (kappa m * R^m) := by
  let S : Set ((Fin m → ℝ) × ℝ) :=
    regionBetween (floor R) (fun u => floor R u + 1) (foot R)
  have hS : MeasurableSet S :=
    measurableSet_regionBetween (floor_meas R)
      ((floor_meas R).add measurable_const) (foot_meas R)
  have hsub : ball (0 : Pt (m+1)) R \ closedBall (axis m) R ⊆
      (coords m) ⁻¹' S := by
    intro z hz
    exact cap_geometry R hR z hz.1 hz.2
  calc
    _ ≤ volume ((coords m) ⁻¹' S) := measure_mono hsub
    _ = (volume : Measure (Fin m → ℝ)).prod volume S :=
      (coords_preserving m).measure_preimage hS.nullMeasurableSet
    _ = _ := region_volume R hR

private theorem cap_measure_open {m : ℕ} (R : ℝ) (hR : 0 < R) :
    volume (ball (0 : Pt (m+1)) R \ ball (axis m) R) ≤
      ENNReal.ofReal (kappa m * R^m) := by
  have hsub : ball (0 : Pt (m+1)) R \ closedBall (axis m) R ⊆
      ball (0 : Pt (m+1)) R \ ball (axis m) R := by
    intro z hz
    exact ⟨hz.1, fun h => hz.2 (ball_subset_closedBall h)⟩
  have hzero : volume ((ball (0 : Pt (m+1)) R \ ball (axis m) R) \
      (ball (0 : Pt (m+1)) R \ closedBall (axis m) R)) = 0 := by
    apply le_antisymm _ bot_le
    calc
      _ ≤ volume (sphere (axis m) R) := by
        apply measure_mono
        intro z hz
        have hz0 : z ∈ closedBall (axis m) R := by
          by_contra h
          exact hz.2 ⟨hz.1.1, h⟩
        simp only [mem_sphere, mem_closedBall] at hz0 hz ⊢
        exact le_antisymm hz0 (le_of_not_gt hz.1.2)
      _ = 0 := Measure.addHaar_sphere (volume : Measure (Pt (m+1))) (axis m) R
  have heq := measure_eq_measure_of_null_sdiff hsub hzero
  rw [← heq]
  exact cap_measure R hR

theorem cap_real {m : ℕ} (R : ℝ) (hR : 0 < R) :
    volume.real (ball (0 : Pt (m+1)) R) - kappa m * R^m ≤
      volume.real (ball (0 : Pt (m+1)) R ∩ ball (axis m) R) := by
  have hcap : volume.real (ball (0 : Pt (m+1)) R \ ball (axis m) R) ≤
      kappa m * R^m := by
    have h := cap_measure_open (m := m) R hR
    have hc : 0 ≤ kappa m * R^m := mul_nonneg (measureReal_nonneg) (pow_nonneg hR.le _)
    have ht : (ENNReal.ofReal (kappa m * R^m)).toReal = kappa m * R^m :=
      ENNReal.toReal_ofReal hc
    exact (ENNReal.toReal_mono (by simp) h).trans_eq ht
  have hsum := measureReal_inter_add_sdiff
    (μ := (volume : Measure (Pt (m+1))))
    (s := ball (0 : Pt (m+1)) R) (t := ball (axis m) R)
    measurableSet_ball measure_ball_lt_top.ne
  linarith

end Contact
