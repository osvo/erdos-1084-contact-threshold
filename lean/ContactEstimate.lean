import ContactLine
import ContactSurface

/-!
# The effective first-order estimate in all dimensions

The coefficient is defined by a sequence of rational bounded-window tests.
The finite estimate here uses the inscribed-ball bound on window overlap.
The manuscript also gives a sharper constant by integration of caps.
-/

noncomputable section
namespace Contact
open Filter Topology
variable {d n k : ℕ}

def coefficient (d : ℕ) : ℝ := ⨆ k : ℕ, (program d k : ℝ)

theorem coefficient_eq (d : ℕ) : coefficient d = optimum d :=
  (optimum_eq_sup d).symm

theorem coefficient_accuracy (d : ℕ) (hk : 1 ≤ k) :
    0 ≤ coefficient d - (program d k : ℝ) ∧
    coefficient d - (program d k : ℝ) ≤ (d:ℝ) / k * coefficient d := by
  rw [coefficient_eq]
  exact program_error d hk

theorem contact_estimate (hd : 2 ≤ d) (hn : 1 ≤ n) :
    coefficient d * ((n:ℝ) - (d:ℝ) * (d + 1) / (d - 1) *
      (n:ℝ) ^ (1 - (d:ℝ)⁻¹)) ≤ (pairMaximum d n : ℝ) ∧
    (pairMaximum d n : ℝ) ≤ coefficient d * n - (min d n : ℕ) := by
  rw [pairMaximum_eq (by omega),coefficient_eq]
  exact ⟨lower_surface hd n,strict_upper (by omega) hn⟩

theorem effective_interval (hd : 2 ≤ d) (hn : 1 ≤ n) (hk : d < k) :
    (program d k : ℝ) * max 0 ((n:ℝ) - factor d * surface d n) ≤ (pairMaximum d n : ℝ) ∧
    (pairMaximum d n : ℝ) ≤
      (program d k : ℝ) / (1 - (d:ℝ)/k) * n - (min d n : ℕ) := by
  rw [pairMaximum_eq (by omega)]
  obtain ⟨hl,hu⟩ := program_sandwich d (show 1 ≤ k by omega)
  constructor
  · rcases le_total ((n:ℝ) - factor d * surface d n) 0 with h|h
    · rw [max_eq_left h,mul_zero]
      exact f_nonneg d n
    rw [max_eq_right h]
    exact (mul_le_mul_of_nonneg_right hu h).trans (lower_surface hd n)
  · have hp : 0 < 1 - (d:ℝ)/k := sub_pos.mpr
      ((div_lt_one (by exact_mod_cast (show 0 < k by omega) : 0 < (k:ℝ))).mpr (by exact_mod_cast hk))
    have ha := (le_div_iff₀' hp).mpr hl
    exact (strict_upper (by omega) hn).trans
      (sub_le_sub (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n)) le_rfl)

theorem asymptotic (hd : 0 < d) :
    0 < coefficient d ∧
    Tendsto (fun n : ℕ => (pairMaximum d n : ℝ) / n) atTop (𝓝 (coefficient d)) := by
  rw [coefficient_eq]
  refine ⟨optimum_pos hd,?_⟩
  by_cases hd1 : d = 1
  · subst d
    rw [line_optimum]
    have he : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hh : Tendsto (fun n : ℕ => 1 - (1:ℝ)/n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub he
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [line,Nat.cast_pred hn,sub_div,div_self (by positivity : (n:ℝ) ≠ 0)]
  simpa only [pairMaximum_eq hd] using (contact_limit (d := d) (by omega))

theorem sharp (hd : 0 < d) (a : ℝ) :
    coefficient d ≤ a ↔ ∀ n : ℕ, (pairMaximum d n : ℝ) ≤ a * n := by
  simp only [coefficient_eq, optimum_best hd, pairMaximum_eq hd]

end Contact
