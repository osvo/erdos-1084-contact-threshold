import ContactBasic
import Mathlib.Analysis.Matrix.Spectrum

/-! Exact spectral moment identities for real symmetric matrices. -/

set_option maxHeartbeats 1000000

noncomputable section
namespace Contact
open Finset Matrix
open scoped Classical

theorem spectral_trace_pow {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.IsHermitian) (m : ℕ) :
    (B ^ m).trace = ∑ i, (hB.eigenvalues i) ^ m := by
  let U := hB.eigenvectorUnitary
  have hpow : B ^ m = (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U)
      (diagonal (fun i => (hB.eigenvalues i) ^ m)) := by
    calc
      B ^ m = ((Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U)
        (diagonal (fun i => hB.eigenvalues i))) ^ m := congrArg (· ^ m) hB.spectral_theorem
      _ = _ := by rw [← map_pow, diagonal_pow]; rfl
  rw [hpow]
  simp only [Unitary.conjStarAlgAut_apply]
  change (((U : Matrix (Fin n) (Fin n) ℝ) *
    diagonal (fun i => hB.eigenvalues i ^ m)) *
    ((star U : unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)).trace = _
  rw [Unitary.star_eq_inv]
  simpa only [Unitary.val_toUnits_apply, Unitary.val_inv_toUnits_apply] using
    (trace_units_conj (Unitary.toUnits U)
      (diagonal fun i => hB.eigenvalues i ^ m)).trans (trace_diagonal _)

theorem trace_sq_eq_sum_entries_sq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hsym : ∀ i j, B i j = B j i) :
    (B ^ 2).trace = ∑ i, ∑ j, (B i j) ^ 2 := by
  simp only [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← hsym i j]

theorem trace_cube_nonneg {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hnn : ∀ i j, 0 ≤ B i j) : 0 ≤ (B ^ 3).trace := by
  have hsq : ∀ i j, 0 ≤ (B ^ 2) i j := by
    intro i j
    rw [pow_two, Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (hnn i k) (hnn k j)
  have hcube : ∀ i j, 0 ≤ (B ^ 3) i j := by
    intro i j
    rw [show B ^ 3 = B ^ 2 * B by simpa using (pow_succ B 2), Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (hsq i k) (hnn k j)
  exact sum_nonneg fun i _ => hcube i i

end Contact
