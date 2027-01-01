import ContactMissing

/-!
# Explicit cube-root form of the deficit bound
-/

noncomputable section
namespace Contact

def third (x : ℝ) := x ^ ((3:ℝ)⁻¹)

theorem cube_third {x : ℝ} (hx : 0 ≤ x) : third x ^ 3 = x := by
  simpa only [third, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hx (show (3 : ℕ) ≠ 0 by decide)

theorem third_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ third x := Real.rpow_nonneg hx _

theorem third_pos {x : ℝ} (hx : 0 < x) : 0 < third x := Real.rpow_pos_of_pos hx _

def ratio (d k : ℕ) := (d+1:ℝ)*k*((k:ℝ)-(d+1)) / ((k:ℝ)-2*(d+1))^2

theorem ratio_pos {d k : ℕ} (hk : 2*(d+1) < k) : 0 < ratio d k := by
  have h : 2*((d:ℝ)+1) < k := by exact_mod_cast hk
  have h1 : 0 < (k:ℝ) - (d+1) := by linarith
  have h2 : 0 < (k:ℝ) - 2*(d+1) := by linarith
  have hp : 0 < k := by omega
  unfold ratio
  positivity

theorem missing_contacts {d n k : ℕ} (hd : 0 < d) (hk : 2*(d+1) < k) (hkn : k ≤ n) :
    ((n:ℝ)-k+1)^2 / (1 + third (ratio d k)) ≤ 2 * deficit d n := by
  have hq := ratio_pos hk
  have ht := third_pos hq
  have h : 2*((d:ℝ)+1) < k := by exact_mod_cast hk
  have h2 : 0 < (k:ℝ) - 2*(d+1) := by linarith
  apply (div_le_iff₀ (by positivity : 0 < 1 + third (ratio d k))).mpr
  apply deficit_lower hd hk hkn ht.le
  rw [cube_third hq.le, ratio, div_mul_cancel₀ _ (by positivity)]

end Contact
