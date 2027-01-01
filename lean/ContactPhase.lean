import ContactTwoMoments
import ContactUniformUpper

/-!
# Explicit inequalities on both sides of the transition
-/

noncomputable section
namespace Contact.Sparse
open Finset
open scoped Classical
variable {n d : ℕ}

def fraction (d n : ℕ) : ℝ := 2 * deficit d n / (n:ℝ)^2
def size (d n : ℕ) : ℝ := (n:ℝ)^2 / (d:ℝ)^3
def scale (d n : ℕ) : ℝ := max (1 / third d) (size d n)

theorem deficit_nonneg (hd : 0 < d) (n : ℕ) : 0 ≤ deficit d n := by
  obtain ⟨s,hs,hcard,he⟩ := attained hd n
  let e : Fin n ≃ s := (equivFinOfCardEq hcard).symm
  have h := gap_count e
  rw [he,← pairMaximum_eq hd] at h
  unfold deficit
  linarith only [h,Nat.cast_nonneg (α := ℝ)
    (supportPairs (gapMatrix (fun i => (e i : Pt d)))).card]

theorem half_remainder (hd : 0 < d) (hn : 8*d ≤ n) :
    (n:ℝ)^2/2 ≤ remainder d n (1/32) := by
  have h1 : 8*(d:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  apply le_trans _ (le_max_right _ _)
  have hs : (4:ℝ)/5*n ≤ (1-1/32)*(n:ℝ)-1 := by linarith
  linarith only [pow_le_pow_left₀ (by positivity) hs 2,
    mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) n),sq_nonneg (n:ℝ)]

theorem sparse_lower (hd : 0 < d) (hn : 8*d ≤ n) :
    min 1 (size d n) ≤ 1024 * fraction d n := by
  have hn0 : 0 < n := by omega
  have h2 : 0 < (n:ℝ)^2 := by positivity
  have h3 : 0 < (d:ℝ)^3 := by positivity
  rw [fraction,← mul_div_assoc]
  apply (le_div_iff₀ h2).mpr
  rcases le_or_gt (2 * deficit d n) ((1/32:ℝ)^2*n^2) with hm | hm
  · have h := two_moments_deficit hd (by omega : 2 ≤ n)
      (by norm_num : (0:ℝ) < 1/32) le_rfl hm
    have h0 := deficit_nonneg hd n
    have hh := pow_le_pow_left₀ (by positivity) (half_remainder hd hn) 3
    have hmain : (n:ℝ)^6 ≤ 1024*(2*deficit d n)*d^3*n^2 := by
      linarith only [h,hh,show 0 ≤ 2*deficit d n * (d:ℝ)^3 * (n:ℝ)^2 by positivity]
    apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h2.le)
    unfold size
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ h3).mpr
    apply (mul_le_mul_iff_of_pos_right h2).mp
    linarith only [hmain]
  · apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h2.le)
    linarith only [hm]

end Contact.Sparse
