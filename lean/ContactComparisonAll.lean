import ContactPhase

/-!
# Uniform comparison of the normalized deficit
-/

noncomputable section
namespace Contact.Sparse
open Finset
open scoped Classical
variable {n d k : ℕ} {η : ℝ}

theorem third_one (hd : 0 < d) : 1 ≤ third d := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  apply (pow_le_pow_iff_left₀ zero_le_one (third_nonneg (Nat.cast_nonneg d))
    (by decide : 3 ≠ 0)).mp
  rwa [one_pow,cube_third (Nat.cast_nonneg d)]

theorem fraction_bounds (hd : 0 < d) (n : ℕ) :
    0 ≤ fraction d n ∧ fraction d n ≤ 1 := by
  have h0 := deficit_nonneg hd n
  constructor
  · unfold fraction; positivity
  by_cases hn : n = 0
  · simp [fraction,hn]
  have hp : (0:ℝ) < n := by positivity
  apply (div_le_iff₀ (pow_pos hp 2)).mpr
  unfold deficit
  rw [Nat.cast_choose_two]
  linarith [Nat.cast_nonneg (α := ℝ) (pairMaximum d n)]

theorem fraction_upper (hd : 0 < d) (hn : 0 < n) :
    fraction d n ≤ 32 * min 1 (scale d n) := by
  have hd0 : 0 < (d:ℝ) := by positivity
  have hn0 : 0 < (n:ℝ) := by positivity
  have h3 := third_pos hd0
  have hc := cube_third hd0.le
  let x : ℝ := max (third d) (2*(n:ℝ)/d)
  have h1 : third d ≤ x := le_max_left _ _
  have h2 : 2*(n:ℝ) ≤ x*d := (div_le_iff₀ hd0).mp (le_max_right _ _)
  have hdx : (d:ℝ) ≤ x^3 := le_trans hc.symm.le (pow_le_pow_left₀ h3.le h1 3)
  have hU := Projected.uniform_upper ((third_one hd).trans h1) hdx h2 hd
  have huv : 8*x^2/(d:ℝ) ≤ 32 * scale d n := by
    rcases le_total (2*(n:ℝ)/d) (third d) with h|h
    · unfold x
      rw [max_eq_left h]
      calc
        _ = 8 * (1 / third d) := by field_simp; linarith only [hc]
        _ ≤ 32 * scale d n := by
          have hge : 1/third d ≤ scale d n := le_max_left _ _
          linarith only [hge,show 0 < 1 / third d by positivity]
    · unfold x
      rw [max_eq_right h]
      calc
        _ = 32 * size d n := by unfold size; field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  rcases le_total 1 (scale d n) with h|h
  · rw [min_eq_left h]
    linarith only [(fraction_bounds hd n).2]
  rw [min_eq_right h]
  apply le_trans _ huv
  apply (div_le_iff₀ (pow_pos hn0 2)).mpr
  have hch : 2*(n.choose 2:ℝ) ≤ (n:ℝ)^2 := by rw [Nat.cast_choose_two]; linarith
  linarith only [hU,mul_le_mul_of_nonneg_left hch (by positivity : 0 ≤ 8*x^2/(d:ℝ))]

end Contact.Sparse
