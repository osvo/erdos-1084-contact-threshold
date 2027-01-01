import ContactBulk
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# An explicit estimate for the error accumulated when filling the remainder
-/

noncomputable section
namespace Contact
open Filter Topology
variable {d n : ℕ}

def root (d n : ℕ) : ℝ := (n : ℝ) ^ (d : ℝ)⁻¹

def surface (d n : ℕ) : ℝ := (n : ℝ) ^ (1 - (d : ℝ)⁻¹)

def factor (d : ℕ) : ℝ := (d : ℝ) * (d+1) / (d-1)

theorem root_pow (hd : 0 < d) (n : ℕ) : root d n ^ d = (n : ℝ) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [root, ← Real.rpow_mul_natCast (Nat.cast_nonneg n), inv_mul_cancel₀ hd', Real.rpow_one]

theorem root_pos (d : ℕ) (hn : 0 < n) : 0 < root d n := by
  unfold root
  positivity

theorem root_tendsto (hd : 0 < d) : Tendsto (root d) atTop atTop :=
  (tendsto_rpow_atTop (show 0 < (d : ℝ)⁻¹ by positivity)).comp tendsto_natCast_atTop_atTop

theorem surface_as_div (d : ℕ) (hn : 0 < n) : surface d n = n / root d n := by
  rw [surface, Real.rpow_sub (show 0 < (n:ℝ) by positivity), Real.rpow_one, root]

theorem surface_zero (hd : 2 ≤ d) : surface d 0 = 0 := by
  have h : (1 : ℝ) < d := by exact_mod_cast hd
  have hp : (0 : ℝ) < 1 - (d : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ h)
  simpa [surface] using Real.zero_rpow hp.ne'

theorem surface_mul (d : ℕ) (hn : 0 < n) : surface d n * root d n = n := by
  rw [surface_as_div d hn, div_mul_cancel₀ _ (root_pos d hn).ne']

theorem tangent (hd : 2 ≤ d) (hn : 0 < n) (l : ℕ) :
    (d : ℝ) * root d n * surface d l ≤ (n : ℝ) + ((d : ℝ) - 1) * l := by
  by_cases hl : l = 0
  · simp [hl,surface_zero hd]
  have hl' : 0 < l := Nat.pos_of_ne_zero hl
  have hd' : 0 < d := by omega
  have hn' := root_pos d hn
  have ht := root_pos d hl'
  have hratio : 0 ≤ root d n / root d l := by positivity
  have h := one_add_mul_le_pow (a := root d n / root d l - 1) (by linarith) d
  rw [show 1 + (root d n / root d l - 1) = root d n / root d l by ring,
      div_pow, root_pow hd', root_pow hd'] at h
  have hh := (le_div_iff₀ (by positivity : (0:ℝ) < l)).mp h
  rw [surface_as_div d hl']
  rw [show (d:ℝ) * root d n * ((l:ℝ) / root d l) =
      (d:ℝ) * (root d n / root d l) * l by ring]
  linarith

theorem fill_loss (hd : 2 ≤ d) (hn : 0 < n) (l : ℕ) :
    ((d:ℝ)+1) / root d n * ((n:ℝ)-l) ≤
    factor d * (surface d n - surface d l) := by
  have h : (1:ℝ) < d := by exact_mod_cast hd
  have hh : 0 < (d:ℝ)-1 := by linarith
  have hu := root_pos d hn
  have hs := tangent hd hn l
  have hb : ((d:ℝ)-1) * ((n:ℝ)-l) ≤
      (d:ℝ) * (surface d n - surface d l) * root d n := by
    nlinarith only [hs,congrArg (fun x : ℝ => (d:ℝ) * x) (surface_mul d hn)]
  unfold factor
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ hu hh]
  nlinarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (d:ℝ)+1)]

theorem fraction_estimate {x : ℝ} (hx : 1 ≤ x) (d : ℕ) :
    1 - (d : ℝ) / x ≤ ((x-1)/x)^d := by
  have hp : 0 < x := by linarith
  have ha : (1 : ℝ) / x ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have h := one_add_mul_le_pow (a := -(1 / x)) (by linarith) d
  rw [show 1 + -(1/x) = (x-1)/x by field_simp; ring] at h
  rw [show 1 - (d:ℝ)/x = 1 + (d:ℝ) * -(1/x) by ring]
  exact h

theorem fraction_for_root {x : ℝ} (d : ℕ) (h : (d:ℝ)+1 ≤ x) (hd : 1 ≤ d) :
    1 - ((d:ℝ)+1) / x ≤ (((x-1)/2-1/2)/((x-1)/2))^d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx : 0 < x := by linarith
  have hy : 0 < x - 1 := by linarith
  have hh : (d:ℝ)/(x-1) ≤ ((d:ℝ)+1)/x := (div_le_div_iff₀ hy hx).mpr (by nlinarith)
  have he : ((x-1)/2-1/2)/((x-1)/2) = (x-1-1)/(x-1) := by field_simp
  rw [he]
  exact (sub_le_sub_left hh 1).trans (fraction_estimate (by linarith) d)

end Contact
