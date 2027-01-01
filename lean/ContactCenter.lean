import ContactGaps
import ContactSpectralGeometry
import ContactMoments
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

set_option maxHeartbeats 2000000

noncomputable section
namespace Contact
open Finset Matrix
open scoped Classical

private def rowGap {d n : ℕ} (p : Fin n → Pt d) (i : Fin n) : ℝ :=
  ∑ j, gapMatrix p i j

private def totalGap {d n : ℕ} (p : Fin n → Pt d) : ℝ :=
  ∑ i, rowGap p i

private def centerCoord {d n : ℕ} (p : Fin n → Pt d)
    (i : Fin n) (a : Fin d) : ℝ :=
  p i a - (∑ k, p k a) / (n : ℝ)

private def centerGram {d n : ℕ} (p : Fin n → Pt d)
    (i j : Fin n) : ℝ :=
  2 * ∑ a, centerCoord p i a * centerCoord p j a

private def centerExpr {d n : ℕ} (p : Fin n → Pt d) (i j : Fin n) : ℝ :=
  (if i = j then (1 : ℝ) else 0) - gapMatrix p i j +
    rowGap p i / (n : ℝ) + rowGap p j / (n : ℝ) -
    1 / (n : ℝ) - totalGap p / (n : ℝ)^2

private theorem centerExpr_symm {d n : ℕ} (p : Fin n → Pt d) (i j : Fin n) :
    centerExpr p i j = centerExpr p j i := by
  simp only [centerExpr, gap_symm p i j]
  by_cases h : i = j
  · subst j; ring
  · simp [h, Ne.symm h]; ring

private theorem gap_dist {d n : ℕ} (p : Fin n → Pt d) (i j : Fin n) :
    (if i = j then (1 : ℝ) else 0) - gapMatrix p i j =
      1 - dist (p i) (p j)^2 := by
  by_cases h : i = j
  · subst j; simp [gapMatrix]
  · simp [gapMatrix, h]

private def distSum {d n : ℕ} (p : Fin n → Pt d) (i : Fin n) : ℝ :=
  ∑ j, dist (p i) (p j)^2

private def distTotal {d n : ℕ} (p : Fin n → Pt d) : ℝ :=
  ∑ i, distSum p i

private theorem rowGap_eq {d n : ℕ} (p : Fin n → Pt d) (i : Fin n) :
    rowGap p i = 1 - (n : ℝ) + distSum p i := by
  have h := Finset.sum_congr rfl (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) =>
    gap_dist p i j)
  simp only [sum_sub_distrib] at h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  simpa [rowGap, distSum] using (show rowGap p i = 1 - (n : ℝ) + distSum p i by
    simp only [rowGap, distSum] at h ⊢
    simp at h
    linarith)

private theorem totalGap_eq {d n : ℕ} (p : Fin n → Pt d) :
    totalGap p = (n : ℝ) * (1 - (n : ℝ)) + distTotal p := by
  simp only [totalGap, rowGap_eq, distTotal, sum_add_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem dist_coord {d n : ℕ} (p : Fin n → Pt d) (i j : Fin n) :
    dist (p i) (p j)^2 = ∑ a : Fin d, (p i a - p j a)^2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Real.dist_eq, sq_abs]

private theorem centerExpr_dist {d n : ℕ} (p : Fin n → Pt d) (hn : 0 < n)
    (i j : Fin n) : centerExpr p i j =
      -dist (p i) (p j)^2 + distSum p i / (n : ℝ) +
      distSum p j / (n : ℝ) - distTotal p / (n : ℝ)^2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [centerExpr, gap_dist, rowGap_eq, rowGap_eq, totalGap_eq]
  field_simp
  ring

private theorem scalar_row {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (∑ j, (x i - x j)^2) = (n : ℝ) * x i ^ 2 -
      2 * x i * (∑ j, x j) + ∑ j, x j ^ 2 := by
  simp_rw [sub_sq]
  simp only [sum_add_distrib, sum_sub_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]

private theorem scalar_total {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, ∑ j, (x i - x j)^2) =
      2 * (n : ℝ) * (∑ i, x i ^ 2) - 2 * (∑ i, x i)^2 := by
  simp_rw [scalar_row x]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem scalar_center {n : ℕ} (x : Fin n → ℝ) (hn : 0 < n)
    (i j : Fin n) :
    2 * (x i - (∑ k, x k) / (n : ℝ)) *
      (x j - (∑ k, x k) / (n : ℝ)) =
    -(x i - x j)^2 + (∑ k, (x i - x k)^2) / (n : ℝ) +
      (∑ k, (x j - x k)^2) / (n : ℝ) -
      (∑ k, ∑ l, (x k - x l)^2) / (n : ℝ)^2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [scalar_row x i, scalar_row x j, scalar_total x]
  field_simp
  ring

private theorem distSum_coord {d n : ℕ} (p : Fin n → Pt d) (i : Fin n) :
    distSum p i = ∑ a : Fin d, ∑ j, (p i a - p j a)^2 := by
  simp only [distSum, dist_coord]
  rw [Finset.sum_comm]

private theorem distTotal_coord {d n : ℕ} (p : Fin n → Pt d) :
    distTotal p = ∑ a : Fin d, ∑ i, ∑ j, (p i a - p j a)^2 := by
  simp only [distTotal, distSum_coord]
  rw [Finset.sum_comm]

private theorem centerGram_eq {d n : ℕ} (p : Fin n → Pt d) (hn : 0 < n)
    (i j : Fin n) : centerGram p i j = centerExpr p i j := by
  rw [centerExpr_dist p hn]
  rw [dist_coord, distSum_coord, distSum_coord, distTotal_coord]
  simp only [centerGram, centerCoord, mul_sum, Finset.sum_div,
    ← sum_add_distrib, ← sum_sub_distrib, ← sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simpa only [Finset.sum_div, mul_assoc] using scalar_center (fun k => p k a) hn i j

private def centeredMatrix {d n : ℕ} (p : Fin n → Pt d) :
    Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun a i => Real.sqrt 2 * centerCoord p i a

private def gramMatrix {d n : ℕ} (p : Fin n → Pt d) :
    Matrix (Fin n) (Fin n) ℝ :=
  (centeredMatrix p)ᴴ * centeredMatrix p

private theorem gramMatrix_apply {d n : ℕ} (p : Fin n → Pt d) (i j : Fin n) :
    gramMatrix p i j = centerGram p i j := by
  simp only [gramMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
    centeredMatrix, Matrix.of_apply, star_trivial, centerGram, mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  calc
    _ = (Real.sqrt 2)^2 * (centerCoord p i a * centerCoord p j a) := by ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private theorem gramMatrix_psd {d n : ℕ} (p : Fin n → Pt d) :
    (gramMatrix p).PosSemidef := by
  exact Matrix.posSemidef_conjTranspose_mul_self (centeredMatrix p)

private theorem gram_cube_nonneg {d n : ℕ} (p : Fin n → Pt d) :
    0 ≤ ∑ i, ∑ j, (centerGram p i j)^3 := by
  let G := gramMatrix p
  have hp : G.PosSemidef := gramMatrix_psd p
  have hp3 : ((G ⊙ G) ⊙ G).PosSemidef := (hp.hadamard hp).hadamard hp
  have h := hp3.dotProduct_mulVec_nonneg (fun _ => (1:ℝ))
  simpa only [dotProduct, mulVec, hadamard_apply, star_trivial,
    one_mul, mul_one, Finset.mul_sum, gramMatrix_apply, G, pow_three, mul_assoc] using h

private theorem center_cube_bound {d n : ℕ} (p : Fin n → Pt d) (hn : 0 < n)
    (ha : ∀ i j, 0 ≤ gapMatrix p i j) :
    0 ≤ ∑ i, ∑ j, ((if i = j then (1:ℝ) else 0) - gapMatrix p i j +
      (∑ l, gapMatrix p i l) / (n : ℝ) +
      (∑ l, gapMatrix p j l) / (n : ℝ))^3 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have htotal : 0 ≤ totalGap p := by
    unfold totalGap rowGap
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => ha i j
  have hle (i j : Fin n) : centerGram p i j ≤
      (if i = j then (1:ℝ) else 0) - gapMatrix p i j +
      (∑ l, gapMatrix p i l) / (n : ℝ) +
      (∑ l, gapMatrix p j l) / (n : ℝ) := by
    rw [centerGram_eq p hn]
    dsimp [centerExpr, rowGap]
    have h1 : 0 ≤ (1:ℝ) / n := div_nonneg (by norm_num) hnpos.le
    have h2 : 0 ≤ totalGap p / (n : ℝ)^2 := div_nonneg htotal (sq_nonneg _)
    linarith
  calc
    0 ≤ ∑ i, ∑ j, (centerGram p i j)^3 := gram_cube_nonneg p
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      exact (show Odd 3 by decide).pow_le_pow.mpr (hle i j)

private theorem gram_symm {d n : ℕ} (p : Fin n → Pt d) (i j : Fin n) :
    gramMatrix p i j = gramMatrix p j i := by
  simp only [gramMatrix_apply, centerGram]
  apply congrArg
  exact Finset.sum_congr rfl (fun a _ => mul_comm _ _)

private theorem gram_hermitian {d n : ℕ} (p : Fin n → Pt d) :
    (gramMatrix p).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
  intro i j
  exact gram_symm p j i

private theorem gram_rank_le {d n : ℕ} (p : Fin n → Pt d) :
    (gramMatrix p).rank ≤ d := by
  calc
    (gramMatrix p).rank ≤ (centeredMatrix p).rank := by
      exact Matrix.rank_mul_le_right _ _
    _ ≤ d := by simpa using Matrix.rank_le_card_height (centeredMatrix p)

private theorem gram_trace_eq {d n : ℕ} (p : Fin n → Pt d) (hn : 0 < n) :
    (gramMatrix p).trace = (n : ℝ) - 1 + totalGap p / (n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hdiag (i : Fin n) : centerExpr p i i =
      1 - 1 / (n : ℝ) + 2 * rowGap p i / (n : ℝ) -
      totalGap p / (n : ℝ)^2 := by
    simp only [centerExpr, gapMatrix, Matrix.of_apply, ite_true]
    ring
  calc
    (gramMatrix p).trace = ∑ i, centerExpr p i i := by
      simp only [Matrix.trace, Matrix.diag, gramMatrix_apply, centerGram_eq p hn]
    _ = ∑ i, (1 - 1 / (n : ℝ) + 2 * rowGap p i / (n : ℝ) -
        totalGap p / (n : ℝ)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hdiag i
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← Finset.sum_div]
      change (n : ℝ) * 1 - (n : ℝ) * (1 / (n : ℝ)) +
        2 * (∑ i, rowGap p i) / (n : ℝ) -
        (n : ℝ) * (totalGap p / (n : ℝ)^2) = _
      rw [show (∑ i, rowGap p i) = totalGap p from rfl]
      field_simp
      ring

private theorem gram_trace_sq_le {d n : ℕ} (p : Fin n → Pt d) :
    (gramMatrix p).trace ^ 2 ≤
      (d : ℝ) * ∑ i, ∑ j, (gramMatrix p i j)^2 := by
  let G := gramMatrix p
  let hG := gram_hermitian p
  let s : Finset (Fin n) := univ.filter fun i => hG.eigenvalues i ≠ 0
  have hs : s.card ≤ d := by
    have hr := hG.rank_eq_card_non_zero_eigs
    rw [Fintype.card_subtype] at hr
    exact hr ▸ gram_rank_le p
  have hsum : (∑ i, hG.eigenvalues i) = ∑ i ∈ s, hG.eigenvalues i := by
    simpa only [s] using (Finset.sum_filter_ne_zero (s := (univ : Finset (Fin n)))
      (f := hG.eigenvalues)).symm
  have hsum2 : (∑ i, hG.eigenvalues i ^ 2) =
      ∑ i ∈ s, hG.eigenvalues i ^ 2 := by
    rw [← Finset.sum_filter_ne_zero (s := (univ : Finset (Fin n)))
      (f := fun i => hG.eigenvalues i ^ 2)]
    apply Finset.sum_congr
    · ext i; simp [s]
    · intro i _; rfl
  have hc := Moments.sum_sq s hG.eigenvalues
  have hcard : (s.card : ℝ) ≤ d := by exact_mod_cast hs
  have hsumsq : 0 ≤ ∑ i ∈ s, hG.eigenvalues i ^ 2 :=
    sum_nonneg fun i _ => sq_nonneg _
  have hbound := mul_le_mul_of_nonneg_right hcard hsumsq
  have htrace : G.trace = ∑ i, hG.eigenvalues i := hG.trace_eq_sum_eigenvalues
  have hsq : (∑ i, hG.eigenvalues i ^ 2) =
      ∑ i, ∑ j, (G i j)^2 := by
    rw [← spectral_trace_pow G hG 2]
    exact trace_sq_eq_sum_entries_sq G (gram_symm p)
  calc
    G.trace ^ 2 = (∑ i ∈ s, hG.eigenvalues i)^2 := by rw [htrace, hsum]
    _ ≤ (s.card : ℝ) * ∑ i ∈ s, hG.eigenvalues i ^ 2 := hc
    _ ≤ (d : ℝ) * ∑ i ∈ s, hG.eigenvalues i ^ 2 := hbound
    _ = _ := by rw [← hsum2, hsq]

private theorem gram_row_zero {d n : ℕ} (p : Fin n → Pt d) (hn : 0 < n)
    (i : Fin n) : (∑ j, gramMatrix p i j) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp only [gramMatrix_apply, centerGram_eq p hn, centerExpr_dist p hn,
    sum_add_distrib, sum_sub_distrib, sum_neg_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
  change -(distSum p i) + (n : ℝ) * (distSum p i / (n : ℝ)) +
    distTotal p / (n : ℝ) - (n : ℝ) * (distTotal p / (n : ℝ)^2) = 0
  field_simp
  ring

private theorem gram_cross_zero {d n : ℕ} (p : Fin n → Pt d) (hn : 0 < n)
    (u : Fin n → ℝ) (c : ℝ) :
    (∑ i, ∑ j, (u i + u j + c) * gramMatrix p i j) = 0 := by
  let G := gramMatrix p
  have hrow (i : Fin n) : (∑ j, G i j) = 0 := gram_row_zero p hn i
  have hcol (j : Fin n) : (∑ i, G i j) = 0 := by
    calc
      _ = ∑ i, G j i := by
        apply Finset.sum_congr rfl
        intro i _
        exact gram_symm p i j
      _ = 0 := hrow j
  have h1 : (∑ i, ∑ j, u i * G i j) = 0 := by
    simp_rw [← Finset.mul_sum, hrow, mul_zero]
    simp
  have h2 : (∑ i, ∑ j, u j * G i j) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hcol, mul_zero]
    simp
  have h3 : (∑ i, ∑ j, c * G i j) = 0 := by
    calc
      _ = ∑ i, c * (∑ j, G i j) := by simp only [Finset.mul_sum]
      _ = 0 := by simp [hrow]
  simp only [add_mul, sum_add_distrib]
  rw [h1, h2, h3]
  ring

private theorem gram_frobenius_le {d n : ℕ} (p : Fin n → Pt d) (hn : 0 < n) :
    (∑ i, ∑ j, (gramMatrix p i j)^2) ≤
      (n : ℝ) + ∑ i, ∑ j, (gapMatrix p i j)^2 := by
  let G := gramMatrix p
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    (if i = j then (1:ℝ) else 0) - gapMatrix p i j
  let u : Fin n → ℝ := fun i => -rowGap p i / (n : ℝ)
  let c : ℝ := 1 / (n : ℝ) + totalGap p / (n : ℝ)^2
  have hdelta (i j : Fin n) : B i j - G i j = u i + u j + c := by
    simp only [B, G, u, c, Matrix.of_apply, gramMatrix_apply, centerGram_eq p hn,
      centerExpr]
    ring
  have hcross : (∑ i, ∑ j, (B i j - G i j) * G i j) = 0 := by
    simpa only [hdelta] using gram_cross_zero p hn u c
  have heq : (∑ i, ∑ j, (B i j)^2) =
      (∑ i, ∑ j, (G i j)^2) +
      (∑ i, ∑ j, (B i j - G i j)^2) +
      2 * (∑ i, ∑ j, (B i j - G i j) * G i j) := by
    have hpoint (i j : Fin n) : (B i j)^2 = (G i j)^2 +
        (B i j - G i j)^2 + 2 * (B i j - G i j) * G i j := by ring
    calc
      _ = ∑ i, ∑ j, ((G i j)^2 + (B i j - G i j)^2 +
          2 * (B i j - G i j) * G i j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact hpoint i j
      _ = _ := by simp only [sum_add_distrib, mul_sum, mul_assoc]
  have hnonneg : 0 ≤ ∑ i, ∑ j, (B i j - G i j)^2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  have hBB : (∑ i, ∑ j, (B i j)^2) =
      (n : ℝ) + ∑ i, ∑ j, (gapMatrix p i j)^2 := by
    have hpoint (i j : Fin n) : (B i j)^2 =
        (if i = j then (1:ℝ) else 0) + (gapMatrix p i j)^2 := by
      by_cases hij : i = j
      · subst j
        simp [B, gapMatrix]
      · simp [B, hij]
    simp_rw [hpoint]
    simp only [sum_add_distrib]
    simp
  rw [hcross] at heq
  rw [hBB] at heq
  nlinarith

theorem centered_gap {d n : ℕ} (p : Fin n → Pt d) (hn : 0 < n)
    (ha : ∀ i j, 0 ≤ gapMatrix p i j) :
    ((n : ℝ) - 1)^2 ≤ (d : ℝ) *
      ((n : ℝ) + ∑ i, ∑ j, (gapMatrix p i j)^2) ∧
    0 ≤ ∑ i, ∑ j,
      ((if i = j then (1:ℝ) else 0) - gapMatrix p i j +
        (∑ l, gapMatrix p i l) / (n : ℝ) +
        (∑ l, gapMatrix p j l) / (n : ℝ))^3 := by
  constructor
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have htotal : 0 ≤ totalGap p := by
      unfold totalGap rowGap
      exact sum_nonneg fun i _ => sum_nonneg fun j _ => ha i j
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    have htrace : (n : ℝ) - 1 ≤ (gramMatrix p).trace := by
      rw [gram_trace_eq p hn]
      exact le_add_of_nonneg_right (div_nonneg htotal hnpos.le)
    calc
      ((n : ℝ) - 1)^2 ≤ (gramMatrix p).trace ^ 2 :=
        pow_le_pow_left₀ (by linarith) htrace 2
      _ ≤ (d : ℝ) * ∑ i, ∑ j, (gramMatrix p i j)^2 := gram_trace_sq_le p
      _ ≤ (d : ℝ) * ((n : ℝ) + ∑ i, ∑ j, (gapMatrix p i j)^2) :=
        mul_le_mul_of_nonneg_left (gram_frobenius_le p hn) (Nat.cast_nonneg _)
  · exact center_cube_bound p hn ha

end Contact
