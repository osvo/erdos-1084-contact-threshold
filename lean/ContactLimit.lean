import ContactOrder

/-!
# Criterion for asymptotically complete contact graphs
-/

noncomputable section
namespace Contact.Sparse
open Finset Filter Topology
open scoped Classical
variable {n d : ℕ}

def contactFraction (d n : ℕ) := (pairMaximum d n:ℝ) / (n.choose 2:ℝ)

theorem contact_gap (hd : 0 < d) (hn : 2 ≤ n) :
    fraction d n ≤ 1-contactFraction d n ∧ 1-contactFraction d n ≤ 2*fraction d n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hp : (0:ℝ) < n.choose 2 := by
    rw [Nat.cast_choose_two]
    exact div_pos (mul_pos hn0 (by linarith)) (by norm_num)
  have he : 1-contactFraction d n = deficit d n / (n.choose 2:ℝ) := by
    unfold deficit contactFraction
    rw [sub_div,div_self hp.ne']
  have h0 := deficit_nonneg hd n
  rw [he,fraction,← mul_div_assoc]
  constructor
  · apply (div_le_div_iff₀ (pow_pos hn0 2) hp).mpr
    rw [Nat.cast_choose_two]
    linarith only [mul_nonneg h0 hn0.le]
  · apply (div_le_div_iff₀ hp (pow_pos hn0 2)).mpr
    rw [Nat.cast_choose_two]
    linarith only [mul_nonneg h0 (mul_nonneg hn0.le (sub_nonneg.mpr hn'))]

theorem size_necessary (hd : 0 < d) (n : ℕ) :
    min 1 (size d n) ≤ 1024 * fraction d n + 64 / (d:ℝ) := by
  rcases le_total (8*d) n with h|h
  · exact (sparse_lower hd h).trans (le_add_of_nonneg_right (by positivity))
  exact ((min_le_right _ _).trans (short_size hd h)).trans
    (le_add_of_nonneg_left (mul_nonneg (by norm_num) (fraction_bounds hd n).1))

theorem contact_threshold (d n : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (hn : ∀ᶠ i in atTop, 2 ≤ n i) :
    Tendsto (fun i => contactFraction (d i) (n i)) atTop (𝓝 1) ↔
    Tendsto (fun i => size (d i) (n i)) atTop (𝓝 0) := by
  have hd' : Tendsto (fun i => (d i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  have hp := hd.eventually (eventually_gt_atTop 0)
  constructor
  · intro h
    have hc : Tendsto (fun i => 1-contactFraction (d i) (n i)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h
    have hu : Tendsto (fun i => 1024*(1-contactFraction (d i) (n i)) +
        64/(d i:ℝ)) atTop (𝓝 0) := by
      simpa using (hc.const_mul 1024).add ((tendsto_const_nhds (x := (64:ℝ))).div_atTop hd')
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact Eventually.of_forall fun i => by unfold size; positivity
    · filter_upwards [hp,hn,hu.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
        with i hi hj hk
      have hmin := size_necessary hi (n i)
      have hgap := (contact_gap hi hj).1
      exact (min_le_iff.mp (hmin.trans
        (add_le_add (mul_le_mul_of_nonneg_left hgap (by norm_num : (0:ℝ) ≤ 1024)) le_rfl))).resolve_left
          (not_le.mpr hk)
  · intro h
    have ht : Tendsto (fun i => third (d i)) atTop atTop :=
      (tendsto_rpow_atTop (show 0 < (3:ℝ)⁻¹ by norm_num)).comp hd'
    have hs : Tendsto (fun i => scale (d i) (n i)) atTop (𝓝 0) := by
      simpa only [scale,max_self] using ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht).max h
    have hlo : Tendsto (fun i => 1-64*scale (d i) (n i)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hs.const_mul 64)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    · filter_upwards [hp,hn] with i hi hj
      have hupper := (fraction_upper hi (by omega : 0 < n i)).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
      linarith only [(contact_gap hi hj).2,hupper]
    · filter_upwards [hp,hn] with i hi hj
      linarith only [(contact_gap hi hj).1,(fraction_bounds hi (n i)).1]

end Contact.Sparse
