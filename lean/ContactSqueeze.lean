import ContactComparison

/-!
# Passage from finite estimates to the leading term
-/

noncomputable section
namespace Contact
open Filter Topology

theorem comparison_tendsto (d n k : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (hk : Tendsto (fun i => (k i : ℝ) / n i) atTop (𝓝 0))
    (hr : Tendsto (fun i => ratio (d i) (k i) / (d i : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun i => comparison (d i) (n i) (k i)) atTop (𝓝 1) := by
  have hd' : Tendsto (fun i => (d i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  have ht : Tendsto (fun i => third (d i)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < (3:ℝ)⁻¹ by norm_num)).comp hd'
  have hz := (tendsto_const_nhds (x := (1:ℝ))).div_atTop ht
  have hu : Tendsto (fun i => third (ratio (d i) (k i) / (d i : ℝ))) atTop (𝓝 1) := by
    simpa only [third,Real.one_rpow] using hr.rpow_const (p := (3:ℝ)⁻¹) (Or.inl one_ne_zero)
  have hnum := ((tendsto_const_nhds (x := (1:ℝ))).sub hk).pow 2
  have h := hnum.div (hz.add hu) (by norm_num : (0:ℝ)+1 ≠ 0)
  simp only [sub_zero, one_pow, zero_add, div_one] at h
  exact h

theorem gap_squeeze (d n k q : ℕ → ℕ)
    (hd : Tendsto d atTop atTop)
    (hsizes : ∀ᶠ i in atTop, 2*(d i+1) < k i ∧ k i ≤ n i)
    (hk : Tendsto (fun i => (k i : ℝ)/n i) atTop (𝓝 0))
    (hr : Tendsto (fun i => ratio (d i) (k i) / (d i : ℝ)) atTop (𝓝 1))
    (hp : ∀ᶠ i in atTop, (q i).Prime ∧ 2 < q i ∧
        (q i-1)*((q i)^2+1) ≤ d i ∧ n i ≤ (q i)^4)
    (hq : Tendsto (fun i => (q i : ℝ) / third (d i)) atTop (𝓝 1)) :
    Tendsto (fun i => relativeGap (d i) (n i)) atTop (𝓝 1) := by
  have hq' : Tendsto (fun i => third (d i) / (q i : ℝ)) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one] using hq.inv₀ one_ne_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (comparison_tendsto d n k hd hk hr) hq'
  · filter_upwards [hd.eventually (eventually_gt_atTop 0), hsizes] with i hi h
    exact comparison_lower hi h.1 h.2
  · filter_upwards [hp] with i h
    exact comparison_upper h.1 h.2.1 h.2.2.1 h.2.2.2

end Contact
