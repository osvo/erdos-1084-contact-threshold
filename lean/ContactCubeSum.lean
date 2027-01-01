import ContactRowEstimate

/-!
# Control of the third moment by sparse row means
-/

noncomputable section
namespace Contact.Sparse
open Finset
open scoped Classical
variable {n : ℕ} {θ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}

def correction (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :=
  4 * mean A i ^ 3 + 3 * mean A i * A i j ^ 2

def entry (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :=
  (if i = j then (1:ℝ) else 0) - A i j + mean A i + mean A j

theorem cube_entry (ha : ∀ i j, 0 ≤ A i j) (hdiag : ∀ i, A i i = 0)
    (hs : ∀ i j, A i j = A j i) (hm : ∀ i, mean A i ≤ 3*θ) (i j : Fin n) :
    entry A i j ^ 3 + A i j ^ 3 ≤ (if i = j then (1+6*θ)^3 else 0) +
      (correction A i j + correction A j i) := by
  have hi := mean_nonneg ha i
  have hj := mean_nonneg ha j
  unfold entry correction
  by_cases he : i = j
  · subst j
    simp only [if_true,hdiag,sub_zero]
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1+mean A i+mean A i)
      (show 1+mean A i+mean A i ≤ 1+6*θ by linarith [hm i]) 3
    linarith only [hh,pow_nonneg hi 3]
  rw [if_neg he,if_neg he,hs j i]
  linarith only [mul_nonneg (add_nonneg hi hj) (sq_nonneg (mean A i - mean A j)),
    mul_nonneg (ha i j) (sq_nonneg (mean A i + mean A j))]

theorem correction_row (ha : ∀ i j, 0 ≤ A i j) (hu : ∀ i j, A i j ≤ 3)
    (hn : 0 < n) (ht : 0 ≤ θ) (i : Fin n) (hr : ((row A i).card:ℝ) ≤ θ*n) :
    (∑ j, correction A i j) ≤ (4*θ^2+3*θ) * ∑ j, A i j ^ 3 := by
  obtain ⟨_,h2,h3⟩ := row_estimate ha hu hn ht i hr
  simp only [correction,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum]
  linarith only [h2,h3]

theorem sum_cube (ha : ∀ i j, 0 ≤ A i j) (hdiag : ∀ i, A i i = 0)
    (hs : ∀ i j, A i j = A j i) (hu : ∀ i j, A i j ≤ 3)
    (hn : 0 < n) (ht : 0 ≤ θ) (hr : ∀ i, ((row A i).card:ℝ) ≤ θ*n)
    (hpos : 0 ≤ ∑ i, ∑ j, entry A i j ^ 3) :
    (1-6*θ-8*θ^2) * (∑ i, ∑ j, A i j ^ 3) ≤ n * (1+6*θ)^3 := by
  have hm (i : Fin n) := (row_estimate ha hu hn ht i (hr i)).1
  have he := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => cube_entry ha hdiag hs hm i j
  simp only [sum_add_distrib] at he
  have hid : (∑ i : Fin n, ∑ j : Fin n, if i = j then (1+6*θ)^3 else 0) =
      n * (1+6*θ)^3 := by simp
  have hc := sum_le_sum (s := univ) (fun i _ => correction_row ha hu hn ht i (hr i))
  rw [← mul_sum] at hc
  have heq : (∑ i, ∑ j, correction A j i) = ∑ i, ∑ j, correction A i j := sum_comm
  rw [heq,hid] at he
  linarith only [he,hc,hpos]

end Contact.Sparse
