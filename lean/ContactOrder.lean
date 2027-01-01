import ContactShort

/-!
# One estimate for all dimensions and all cardinalities outside the narrow strip
-/

noncomputable section
namespace Contact.Sparse
open Finset
open scoped Classical
variable {n d : ℕ} {η : ℝ}

theorem short_size (hd : 0 < d) (hn : n ≤ 8*d) :
    size d n ≤ 64 / d := by
  have h : (n:ℝ) ≤ 8*d := by exact_mod_cast hn
  have h' := pow_le_pow_left₀ (Nat.cast_nonneg n) h 2
  unfold size
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α := ℝ) d)]

theorem phase_comparison (hd : 0 < d) (hn : 0 < n) (hη : 0 < η) (h1 : η ≤ 1)
    (hg : 2*(d+1:ℝ)+2*η*n ≤ n) :
    η^3 / 1024 * min 1 (scale d n) ≤ fraction d n ∧
    fraction d n ≤ 32 * min 1 (scale d n) := by
  have h0 := (fraction_bounds hd n).1
  have h := small_lower hd hn hη h1 hg
  refine ⟨?_,fraction_upper hd hn⟩
  unfold scale
  rcases le_total (size d n) (1 / third d) with hu|hu
  · rw [max_eq_left hu]
    have hm := min_le_right (1:ℝ) (1/third d)
    linarith only [h,h0,mul_le_mul_of_nonneg_left hm (pow_pos hη 3).le]
  rw [max_eq_right hu]
  rcases le_total (8*d) n with hl|hl
  · have hm := sparse_lower hd hl
    have hs : 0 ≤ min 1 (size d n) := by unfold size; positivity
    have hpow := pow_le_pow_left₀ hη.le h1 3
    linarith only [hm,mul_le_mul_of_nonneg_right hpow hs]
  · have ht : third d ≤ (d:ℝ) := by
      have he := pow_le_pow_right₀ (third_one hd) (show 1 ≤ (3:ℕ) by decide)
      rwa [pow_one,cube_third (Nat.cast_nonneg d)] at he
    have hle : min 1 (size d n) ≤ 64 / third d :=
      ((min_le_right _ _).trans (short_size hd hl)).trans
        (div_le_div_of_nonneg_left (by norm_num) (third_pos (by positivity)) ht)
    rw [show 64 / third d = 64 * (1 / third d) by ring] at hle
    linarith only [h,h0,mul_le_mul_of_nonneg_left hle (pow_pos hη 3).le]

end Contact.Sparse
