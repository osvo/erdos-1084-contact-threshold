import ContactComparisonAll

/-!
# The complete order estimate beyond the cross polytope by a fixed proportion
-/

noncomputable section
namespace Contact.Sparse
open Finset
open scoped Classical
variable {n d k : ℕ} {η : ℝ}

theorem ratio_bound (hd : 0 < d) (hk : 2 * (d+1) < k) (hkn : k ≤ n)
    (hη : 0 < η) (h1 : η ≤ 1)
    (hm : η*n ≤ (k:ℝ) - 2*(d+1)) :
    third (ratio d k) ≤ 2*third d/η := by
  have hd0 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hp := third_pos (show 0 < (d:ℝ) by positivity)
  have hk1 : (k:ℝ) ≤ n := by exact_mod_cast hkn
  have hn : 0 < n := by omega
  have hkn0 : (0:ℝ) < (k:ℝ) - 2*(d+1) := by
    exact lt_of_lt_of_le (by positivity) hm
  have h2 : (d+1:ℝ)*k*(k-(d+1)) ≤ 2*d*(n:ℝ)^2 := by
    calc
      _ ≤ (d+1:ℝ)*k*k := by gcongr; linarith
      _ ≤ (2*d:ℝ)*n*n := by gcongr; linarith
      _ = _ := by ring
  have h3 : 2*(d:ℝ)*n^2*η^3 ≤ (2*third d)^3*((k:ℝ)-2*(d+1))^2 := by
    have hle : η^3 ≤ η^2 := pow_le_pow_of_le_one hη.le h1 (by decide)
    rw [mul_pow,cube_third (Nat.cast_nonneg d)]
    calc
      _ ≤ (2:ℝ)^3*d*(η*n)^2 := by
        linarith only [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2*(d:ℝ)*n^2),
          show 0 ≤ (d:ℝ)*n^2*η^2 by positivity]
      _ ≤ _ := by gcongr
  have hr := ratio_pos hk
  apply (pow_le_pow_iff_left₀ (third_nonneg hr.le)
    (by positivity : 0 ≤ 2*third d/η) (by decide : 3 ≠ 0)).mp
  rw [cube_third hr.le,ratio,div_pow]
  exact (div_le_div_iff₀ (pow_pos hkn0 2) (pow_pos hη 3)).mpr
    ((mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ η^3)).trans h3)

theorem small_lower (hd : 0 < d) (hn : 0 < n) (hη : 0 < η) (h1 : η ≤ 1)
    (hg : 2*(d+1:ℝ)+2*η*n ≤ n) :
    η^3 * (1 / third d) ≤ 3 * fraction d n := by
  let k := ⌈2*(d+1:ℝ)+η*n⌉₊
  have hp := third_pos (show 0 < (d:ℝ) by positivity)
  have hn0 : 0 < (n:ℝ) := by positivity
  have hsmall : 2*(d+1:ℝ)+η*n ≤ k := Nat.le_ceil _
  have hbig : (k:ℝ) < 2*(d+1:ℝ)+η*n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hkn : k ≤ n := Nat.ceil_le.mpr (by linarith [mul_pos hη hn0])
  have hk : 2*(d+1) < k := by
    have h : 2*(d+1:ℝ) < k := by linarith [mul_pos hη hn0]
    exact_mod_cast h
  have hab : η*n ≤ (k:ℝ)-2*(d+1) := by linarith
  have hc := (le_div_iff₀ hη).mp
    (show 1+third (ratio d k) ≤ 3*third d/η by
      have h := (le_div_iff₀ hη).mp (ratio_bound hd hk hkn hη h1 hab)
      apply (le_div_iff₀ hη).mpr
      linarith [third_one hd])
  have htt := third_pos (ratio_pos hk)
  have hgap := (div_le_iff₀ (by positivity : 0 < 1 + third (ratio d k))).mp
    (missing_contacts hd hk hkn)
  have hlt : η*(n:ℝ) ≤ n-(k:ℝ)+1 := by linarith
  have hs := (pow_le_pow_left₀ (mul_pos hη hn0).le hlt 2).trans hgap
  have hnn := deficit_nonneg hd n
  rw [fraction,← mul_div_assoc,← mul_div_assoc]
  apply (div_le_div_iff₀ hp (pow_pos hn0 2)).mpr
  linarith only [mul_le_mul_of_nonneg_right hs hη.le,
    mul_le_mul_of_nonneg_left hc hnn]

end Contact.Sparse
