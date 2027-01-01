import ContactSpectralGeometry
import ContactSpectralMoments
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Ring

set_option maxHeartbeats 1000000
open Finset Matrix WithLp
open scoped Classical InnerProductSpace
noncomputable section
namespace Contact

theorem spectral_quad {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.IsHermitian) (v : Fin n → ℝ) :
    (∑ j, v j * (B *ᵥ v) j) =
      ∑ i, hB.eigenvalues i *
        ((hB.eigenvectorBasis).repr (toLp 2 v) i) ^ 2 := by
  let b := hB.eigenvectorBasis
  let X : EuclideanSpace ℝ (Fin n) := toLp 2 v
  let L := B.toEuclideanLin
  have hL : L.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have hb (i : Fin n) : L (b i) = hB.eigenvalues i • b i := by
    apply PiLp.ext
    intro j
    exact congrFun (hB.mulVec_eigenvectorBasis i) j
  have hinner : ⟪X, L X⟫_ℝ = ∑ i, hB.eigenvalues i * (b.repr X i) ^ 2 := by
    rw [← b.sum_inner_mul_inner X (L X)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hL (b i) X, hb]
    simp only [real_inner_smul_left, OrthonormalBasis.repr_apply_apply,
      real_inner_comm X (b i)]
    ring
  convert hinner using 1
  · simp only [X, L, Matrix.toLpLin_toLp 2 2, Matrix.toLin'_apply,
      EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem orthonormal_repr_subset {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (s : Finset (Fin n)) (g : s → ℝ) (j : Fin n) :
    b.repr (∑ i : s, g i • b i) j =
        if hj : j ∈ s then g ⟨j, hj⟩ else 0 := by
  simp only [map_sum, map_smul, OrthonormalBasis.repr_self]
  by_cases hj : j ∈ s
  · have heq (x : s) : (j = (x : Fin n)) ↔ (⟨j, hj⟩ : s) = x := by
      simp [Subtype.ext_iff]
    simp only [dif_pos hj]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp [heq, Finset.sum_ite_eq]
  · have hne (x : s) : j ≠ (x : Fin n) := by
      intro h
      apply hj
      exact h ▸ x.property
    simp only [dif_neg hj]
    simp [hne]

theorem spectral_norm_sq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.IsHermitian) (v : Fin n → ℝ) :
    (∑ j, v j ^ 2) =
      ∑ i, ((hB.eigenvectorBasis).repr (toLp 2 v) i) ^ 2 := by
  have h := (hB.eigenvectorBasis).repr.inner_map_map (toLp 2 v) (toLp 2 v)
  simpa only [EuclideanSpace.inner_toLp_toLp, PiLp.inner_apply,
    dotProduct, star_trivial, real_inner_self_eq_norm_sq,
    Real.norm_eq_abs, sq_abs] using h.symm

theorem negative_eigenvalue_card_le_finrank {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian)
    (F : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] V)
    (hQ : ∀ x, F x = 0 →
      0 ≤ ∑ j, (x j) * (B *ᵥ (x : Fin n → ℝ)) j) :
    (Finset.univ.filter fun i => hB.eigenvalues i < 0).card ≤ Module.finrank ℝ V := by
  let s : Finset (Fin n) := Finset.univ.filter fun i => hB.eigenvalues i < 0
  have hLI : LinearIndependent ℝ (fun i : s => F (hB.eigenvectorBasis i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let x : EuclideanSpace ℝ (Fin n) := ∑ j : s, g j • hB.eigenvectorBasis j
    have hx : F x = 0 := by
      simpa only [x, map_sum, map_smul] using hg
    have hrepr (j : Fin n) : (hB.eigenvectorBasis).repr x j =
        if hj : j ∈ s then g ⟨j, hj⟩ else 0 :=
      orthonormal_repr_subset hB.eigenvectorBasis s g j
    have hsum_nonpos :
        (∑ j, hB.eigenvalues j * ((hB.eigenvectorBasis).repr x j) ^ 2) ≤ 0 := by
      apply sum_nonpos
      intro j _
      rw [hrepr]
      split_ifs with hj
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt (Finset.mem_filter.mp hj).2)
          (sq_nonneg _)
      · simp
    have hsum_nonneg :
        0 ≤ (∑ j, hB.eigenvalues j * ((hB.eigenvectorBasis).repr x j) ^ 2) := by
      have hQx := hQ x hx
      simpa only [spectral_quad B hB (x : Fin n → ℝ), toLp_ofLp] using hQx
    have hsum_zero :
        (∑ j, hB.eigenvalues j * ((hB.eigenvectorBasis).repr x j) ^ 2) = 0 :=
      le_antisymm hsum_nonpos hsum_nonneg
    have hzero : hB.eigenvalues i * ((hB.eigenvectorBasis).repr x i) ^ 2 = 0 := by
      exact (sum_eq_zero_iff_of_nonpos (by
        intro j _
        rw [hrepr]
        split_ifs with hj
        · exact mul_nonpos_of_nonpos_of_nonneg
            (le_of_lt (Finset.mem_filter.mp hj).2) (sq_nonneg _)
        · simp)).mp hsum_zero i (Finset.mem_univ (i : Fin n))
    rw [hrepr, dif_pos i.property] at hzero
    have hi : hB.eigenvalues i ≠ 0 := ne_of_lt (Finset.mem_filter.mp i.property).2
    exact (sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left hi))
  simpa only [s, Fintype.card_coe] using hLI.fintype_card_le_finrank

theorem spectrum_card_le_finrank_of_nonneg {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (e : Fin n → ℝ)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] V)
    (hQ : ∀ x, F x = 0 → 0 ≤ ∑ j, e j * (b.repr x j) ^ 2) :
    (Finset.univ.filter fun i => e i < 0).card ≤ Module.finrank ℝ V := by
  let s : Finset (Fin n) := Finset.univ.filter fun i => e i < 0
  have hLI : LinearIndependent ℝ (fun i : s => F (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let x : EuclideanSpace ℝ (Fin n) := ∑ j : s, g j • b j
    have hx : F x = 0 := by simpa only [x, map_sum, map_smul] using hg
    have hrepr (j : Fin n) : b.repr x j =
        if hj : j ∈ s then g ⟨j, hj⟩ else 0 := orthonormal_repr_subset b s g j
    have hsum_nonpos : (∑ j, e j * (b.repr x j) ^ 2) ≤ 0 := by
      apply sum_nonpos
      intro j _
      rw [hrepr]
      split_ifs with hj
      · exact mul_nonpos_of_nonpos_of_nonneg
          (le_of_lt (Finset.mem_filter.mp hj).2) (sq_nonneg _)
      · simp
    have hsum_zero : (∑ j, e j * (b.repr x j) ^ 2) = 0 :=
      le_antisymm hsum_nonpos (hQ x hx)
    have hzero : e i * (b.repr x i) ^ 2 = 0 := by
      exact (sum_eq_zero_iff_of_nonpos (by
        intro j _
        rw [hrepr]
        split_ifs with hj
        · exact mul_nonpos_of_nonpos_of_nonneg
            (le_of_lt (Finset.mem_filter.mp hj).2) (sq_nonneg _)
        · simp)).mp hsum_zero i (Finset.mem_univ (i : Fin n))
    rw [hrepr, dif_pos i.property] at hzero
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left
      (ne_of_lt (Finset.mem_filter.mp i.property).2))
  simpa only [s, Fintype.card_coe] using hLI.fintype_card_le_finrank

theorem above_one_card_le_finrank {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian)
    (F : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] V)
    (hQ : ∀ x, F x = 0 →
      (∑ j, (x j) * (B *ᵥ (x : Fin n → ℝ)) j) ≤ ∑ j, (x j) ^ 2) :
    (Finset.univ.filter fun i => 1 < hB.eigenvalues i).card ≤ Module.finrank ℝ V := by
  have h := spectrum_card_le_finrank_of_nonneg
    (fun i => 1 - hB.eigenvalues i) hB.eigenvectorBasis F (by
      intro x hx
      have hQx := hQ x hx
      rw [spectral_quad B hB (x : Fin n → ℝ),
        spectral_norm_sq B hB (x : Fin n → ℝ)] at hQx
      simp only [sub_mul, one_mul, sum_sub_distrib]
      linarith)
  simpa only [sub_neg] using h

theorem below_one_card_le_finrank {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian)
    (F : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] V)
    (hQ : ∀ x, F x = 0 →
      (∑ j, (x j) ^ 2) ≤ ∑ j, (x j) * (B *ᵥ (x : Fin n → ℝ)) j) :
    (Finset.univ.filter fun i => hB.eigenvalues i < 1).card ≤ Module.finrank ℝ V := by
  have h := spectrum_card_le_finrank_of_nonneg
    (fun i => hB.eigenvalues i - 1) hB.eigenvectorBasis F (by
      intro x hx
      have hQx := hQ x hx
      rw [spectral_quad B hB (x : Fin n → ℝ),
        spectral_norm_sq B hB (x : Fin n → ℝ)] at hQx
      simp only [sub_mul, one_mul, sum_sub_distrib]
      linarith)
  simpa only [sub_neg] using h

end Contact
