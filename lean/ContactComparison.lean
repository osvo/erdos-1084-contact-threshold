import ContactRoot

/-!
# Normalized bounds on the deficit
-/

noncomputable section
namespace Contact
open Finset Filter Topology
open scoped Classical
variable {d n k q : ℕ}

def relativeGap (d n : ℕ) := 2 * deficit d n * third d / (n:ℝ)^2

def comparison (d n k : ℕ) :=
  (1 - (k:ℝ)/n)^2 / (1/third d + third (ratio d k / (d:ℝ)))

theorem comparison_lower (hd : 0 < d) (hk : 2*(d+1) < k) (hkn : k ≤ n) :
    comparison d n k ≤ relativeGap d n := by
  have hp : 0 < (d:ℝ) := by positivity
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr := ratio_pos hk
  have ht := third_pos hp
  have hv := third_pos hr
  have hm := missing_contacts hd hk hkn
  have hkn' : (k:ℝ) ≤ n := by exact_mod_cast hkn
  have hw : ((n:ℝ)-k)^2 / (1+third (ratio d k)) ≤ 2 * deficit d n := by
    apply le_trans _ hm
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity)
  have hx : third (ratio d k / (d:ℝ)) = third (ratio d k) / third d := by
    exact Real.div_rpow hr.le hp.le _
  unfold comparison relativeGap
  rw [hx, ← add_div]
  apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw ht.le)
    (by positivity : 0 ≤ (n:ℝ)^2))
  apply le_of_eq
  field_simp

theorem comparison_upper (hq : q.Prime) (hq2 : 2 < q)
    (hd : (q-1)*(q^2+1) ≤ d) (hn : n ≤ q^4) :
    relativeGap d n ≤ third d / (q:ℝ) := by
  have h := deficit_upper hq hq2 hd hn
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have ht := third_nonneg (Nat.cast_nonneg d)
  rcases Nat.eq_zero_or_pos n with rfl|hn0
  · simpa [relativeGap] using div_nonneg ht hq0.le
  rw [Nat.cast_choose_two] at h
  have hc : 2 * deficit d n ≤ (n:ℝ)^2 / q := by
    apply le_trans (b := ((n:ℝ) * (n-1)) / (q+1))
    · apply le_trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
      exact le_of_eq (by ring)
    rw [div_le_div_iff₀ (by positivity) hq0]
    nlinarith only [show (0:ℝ) ≤ n*q by positivity,sq_nonneg (n:ℝ)]
  unfold relativeGap
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc ht) (sq_nonneg _))
  apply le_of_eq
  field_simp

end Contact
