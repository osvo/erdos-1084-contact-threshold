import ContactSpectralMoments
import Mathlib.Tactic.Ring

set_option maxHeartbeats 2000000
open Finset Matrix
open scoped Classical
noncomputable section
namespace Contact

theorem scalar_distance_quad {n : ℕ} (z x : Fin n → ℝ) :
    (∑ i, ∑ j, z i * z j * (x i - x j) ^ 2) =
      2 * (∑ i, z i * x i ^ 2) * (∑ i, z i) -
      2 * (∑ i, z i * x i) ^ 2 := by
  have h1 : (∑ i, ∑ j, z i * z j * x i ^ 2) =
      (∑ i, z i * x i ^ 2) * (∑ j, z j) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h2 : (∑ i, ∑ j, z i * z j * x i * x j) =
      (∑ i, z i * x i) ^ 2 := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h3 : (∑ i, ∑ j, z i * z j * x j ^ 2) =
      (∑ i, z i) * (∑ j, z j * x j ^ 2) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h4 : (∑ i, ∑ j, z i * z j * x i * x j * 2) =
      (∑ i, ∑ j, z i * z j * x i * x j) * 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
  have hm : (∑ i, ∑ j, z i * z j * (2 * x i * x j)) =
      2 * (∑ i, ∑ j, z i * z j * x i * x j) := by
    calc
      _ = (∑ i, ∑ j, z i * z j * x i * x j * 2) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [h4]; ring
  calc
    _ = (∑ i, ∑ j, z i * z j * x i ^ 2) -
          2 * (∑ i, ∑ j, z i * z j * x i * x j) +
          (∑ i, ∑ j, z i * z j * x j ^ 2) := by
        simp_rw [sub_sq, mul_add, mul_sub]
        simp only [sum_add_distrib, sum_sub_distrib]
        rw [hm]
    _ = _ := by rw [h1, h2, h3]; ring

theorem euclidean_distance_quad {n d : ℕ} (p : Fin n → Pt d) (z : Fin n → ℝ)
    (hz : ∑ i, z i = 0) :
    (∑ i, ∑ j, z i * z j * dist (p i) (p j) ^ 2) =
      -2 * ∑ a : Fin d, (∑ i, z i * p i a) ^ 2 := by
  have hd (i j : Fin n) : dist (p i) (p j) ^ 2 =
      ∑ a : Fin d, (p i a - p j a) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp only [Real.dist_eq, sq_abs]
  simp_rw [hd, Finset.mul_sum]
  calc
    (∑ i, ∑ j, ∑ a : Fin d, z i * z j * (p i a - p j a) ^ 2) =
        ∑ a : Fin d, ∑ i, ∑ j, z i * z j * (p i a - p j a) ^ 2 := by
      calc
        _ = ∑ i, ∑ a : Fin d, ∑ j, z i * z j * (p i a - p j a) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
        _ = _ := by rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [scalar_distance_quad z (fun i => p i _), hz]
      simp only [mul_zero, zero_sub]
      simp only [neg_mul]

theorem weighted_quad_formula {n d : ℕ} (p : Fin n → Pt d)
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, A i j = if i = j then 0 else dist (p i) (p j) ^ 2 - 1)
    (w v : Fin n → ℝ)
    (hB : ∀ i j, B i j = w i * A i j * w j)
    (hz : ∑ i, w i * v i = 0) :
    (∑ i, ∑ j, v i * B i j * v j) =
      (∑ i, (w i * v i) ^ 2) -
      2 * ∑ a : Fin d, (∑ i, w i * v i * p i a) ^ 2 := by
  let z : Fin n → ℝ := fun i => w i * v i
  have hz' : ∑ i, z i = 0 := hz
  have hbij (i j : Fin n) :
      v i * B i j * v j = z i * z j * dist (p i) (p j) ^ 2 -
        z i * z j + if i = j then z i ^ 2 else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [hB, hA, ite_true, dist_self, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, z]
      ring
    · simp only [hB, hA, hij, ite_false, z]
      ring
  have hconst : (∑ i, ∑ j, z i * z j) = 0 := by
    calc
      _ = (∑ i, z i) * (∑ j, z j) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
      _ = 0 := by rw [hz']; ring
  have hdiag : (∑ i, ∑ j, if i = j then z i ^ 2 else 0) =
      ∑ i, z i ^ 2 := by simp
  simp_rw [hbij]
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [euclidean_distance_quad p z hz', hconst, hdiag]
  ring

theorem quad_eq_double {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    (∑ i, v i * (B *ᵥ v) i) = ∑ i, ∑ j, v i * B i j * v j := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end Contact
