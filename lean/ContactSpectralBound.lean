import ContactSpectralConstraints
import Mathlib.LinearAlgebra.Matrix.Gershgorin

open Finset Matrix
open scoped Classical
noncomputable section
namespace Contact

theorem eigen_le_row_bound {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.IsHermitian) (hdiag : ∀ i, B i i = 0)
    (hnn : ∀ i j, 0 ≤ B i j) (T : ℝ)
    (hrow : ∀ i, ∑ j, B i j ≤ T) (i : Fin n) :
    hB.eigenvalues i ≤ T := by
  have hmem : hB.eigenvalues i ∈ spectrum ℝ B.toLin' := by
    rw [Matrix.spectrum_toLin']
    exact hB.eigenvalues_mem_spectrum_real i
  have heig : Module.End.HasEigenvalue B.toLin' (hB.eigenvalues i) :=
    Module.End.hasEigenvalue_iff_mem_spectrum.mpr hmem
  obtain ⟨j, hj⟩ := eigenvalue_mem_ball heig
  rw [Metric.mem_closedBall, Real.dist_eq, hdiag] at hj
  have habs : |hB.eigenvalues i| ≤ T := by
    calc
      |hB.eigenvalues i| ≤ ∑ k ∈ univ.erase j, ‖B j k‖ := by simpa using hj
      _ = ∑ k ∈ univ.erase j, B j k := by
        apply sum_congr rfl
        intro k _
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn j k)]
      _ = ∑ k, B j k := by
        simp [hdiag]
      _ ≤ T := hrow j
  exact (le_abs_self _).trans habs

end Contact
