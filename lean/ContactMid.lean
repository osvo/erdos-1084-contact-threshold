import ContactRoot

noncomputable section
namespace Contact

open Filter
open scoped Topology

private def midK (d n : ℕ) : ℕ :=
  ⌈Real.sqrt (((d : ℝ) + 1) / n) * n⌉₊ + 3 * (d + 1)

private theorem mid_bounds (d n : ℕ) (hn : 0 < n) :
    2 * (d + 1) < midK d n ∧
    0 ≤ (midK d n : ℝ) / n ∧
    (midK d n : ℝ) / n ≤
      Real.sqrt (((d : ℝ) + 1) / n) + 1 / n + 3 * (((d : ℝ) + 1) / n) ∧
    0 ≤ ((d : ℝ) + 1) / midK d n ∧
    ((d : ℝ) + 1) / midK d n ≤ Real.sqrt (((d : ℝ) + 1) / n) := by
  let x : ℝ := ((d : ℝ) + 1) / n
  let s : ℝ := Real.sqrt x
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = x := Real.sq_sqrt hx
  have hc1 : s * (n : ℝ) ≤ (⌈s * n⌉₊ : ℝ) := Nat.le_ceil _
  have hc2 : (⌈s * n⌉₊ : ℝ) < s * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hkd : 2 * (d + 1) < midK d n := by
    unfold midK
    omega
  have hkR : (0 : ℝ) < midK d n := by exact_mod_cast (by omega : 0 < midK d n)
  have hklower : s * n ≤ (midK d n : ℝ) := by
    unfold midK
    push_cast
    linarith
  have hkupper : (midK d n : ℝ) ≤ s * n + 1 + 3 * ((d : ℝ) + 1) := by
    unfold midK
    push_cast
    linarith
  have hprod : ((d : ℝ) + 1) ≤ s * midK d n := by
    have heq : (d : ℝ) + 1 = s ^ 2 * n := by
      rw [hsq]
      dsimp [x]
      field_simp
    nlinarith
  refine ⟨hkd, div_nonneg (Nat.cast_nonneg _) hnR.le, ?_, div_nonneg (by positivity) hkR.le, ?_⟩
  · dsimp [s, x] at *
    apply (div_le_iff₀ hnR).2
    field_simp
    nlinarith
  · exact (div_le_iff₀ hkR).2 hprod

private theorem ratio_mid_formula (d k : ℕ) (hd : 0 < d) (hk : 2 * (d + 1) < k) :
    ratio d k / (d : ℝ) =
      (1 + 1 / (d : ℝ)) *
      (1 - ((d : ℝ) + 1) / k) /
      (1 - 2 * (((d : ℝ) + 1) / k)) ^ 2 := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (by omega : 0 < k))
  have hsub : (k : ℝ) - 2 * ((d : ℝ) + 1) ≠ 0 := by
    have hh : (2 : ℝ) * (d + 1) < k := by exact_mod_cast hk
    linarith
  have hsub2 : 1 - 2 * (((d : ℝ) + 1) / k) ≠ 0 := by
    intro he
    apply hsub
    calc
      (k : ℝ) - 2 * ((d : ℝ) + 1) =
          (k : ℝ) * (1 - 2 * (((d : ℝ) + 1) / k)) := by field_simp
      _ = 0 := by rw [he]; ring
  unfold ratio
  field_simp

theorem intermediate_exists (d n : ℕ → ℕ)
    (hd : Tendsto d atTop atTop) (hn : Tendsto n atTop atTop)
    (h : Tendsto (fun i => (d i : ℝ) / n i) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ,
      (∀ᶠ i in atTop, 2 * (d i + 1) < k i ∧ k i ≤ n i) ∧
      Tendsto (fun i => (k i : ℝ) / n i) atTop (𝓝 0) ∧
      Tendsto (fun i => ratio (d i) (k i) / (d i : ℝ)) atTop (𝓝 1) := by
  let k : ℕ → ℕ := fun i => midK (d i) (n i)
  have hnR : Tendsto (fun i => (n i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hdR : Tendsto (fun i => (d i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  have hninv : Tendsto (fun i => (1 : ℝ) / n i) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hnR
  have hdinv : Tendsto (fun i => (1 : ℝ) / d i) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hdR
  have hx : Tendsto (fun i => ((d i : ℝ) + 1) / n i) atTop (𝓝 0) := by
    simpa [add_div] using h.add hninv
  have hs : Tendsto (fun i => Real.sqrt (((d i : ℝ) + 1) / n i)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp hx
  have hright : Tendsto
      (fun i => Real.sqrt (((d i : ℝ) + 1) / n i) + 1 / (n i : ℝ) +
        3 * (((d i : ℝ) + 1) / n i)) atTop (𝓝 0) := by
    convert (hs.add hninv).add (hx.const_mul 3) using 1
    norm_num
  have hnpos : ∀ᶠ i in atTop, 0 < n i := by
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with i hi
    omega
  have hdpos : ∀ᶠ i in atTop, 0 < d i := by
    filter_upwards [hd.eventually (eventually_ge_atTop 1)] with i hi
    omega
  have hb : ∀ᶠ i in atTop,
      2 * (d i + 1) < k i ∧
      0 ≤ (k i : ℝ) / n i ∧
      (k i : ℝ) / n i ≤ Real.sqrt (((d i : ℝ) + 1) / n i) +
        1 / n i + 3 * (((d i : ℝ) + 1) / n i) ∧
      0 ≤ ((d i : ℝ) + 1) / k i ∧
      ((d i : ℝ) + 1) / k i ≤ Real.sqrt (((d i : ℝ) + 1) / n i) := by
    filter_upwards [hnpos] with i hi
    exact mid_bounds (d i) (n i) hi
  have hkfrac : Tendsto (fun i => (k i : ℝ) / n i) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hright
      (hb.mono (fun i hi => hi.2.1)) (hb.mono (fun i hi => hi.2.2.1))
  have ha : Tendsto (fun i => ((d i : ℝ) + 1) / k i) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (hb.mono (fun i hi => hi.2.2.2.1)) (hb.mono (fun i hi => hi.2.2.2.2))
  have hle : ∀ᶠ i in atTop, (k i : ℝ) / n i < 1 :=
    hkfrac.eventually (gt_mem_nhds (by norm_num))
  have hkn : ∀ᶠ i in atTop, k i ≤ n i := by
    filter_upwards [hle, hnpos] with i hi hn0
    have hn0R : (0 : ℝ) < n i := by exact_mod_cast hn0
    have hkr : (k i : ℝ) < n i := by
      simpa only [one_mul] using (div_lt_iff₀ hn0R).1 hi
    exact_mod_cast hkr.le
  have hform : Tendsto (fun i =>
      (1 + 1 / (d i : ℝ)) * (1 - ((d i : ℝ) + 1) / k i) /
      (1 - 2 * (((d i : ℝ) + 1) / k i)) ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun i => 1 + 1 / (d i : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hdinv
    have h2 : Tendsto (fun i => 1 - ((d i : ℝ) + 1) / k i) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub ha
    have h3 : Tendsto (fun i => 1 - 2 * (((d i : ℝ) + 1) / k i))
        atTop (𝓝 (1 - 2 * 0)) := tendsto_const_nhds.sub (ha.const_mul 2)
    have h4 := (h1.mul h2).div (h3.pow 2) (by norm_num : (1 - 2 * (0 : ℝ)) ^ 2 ≠ 0)
    convert h4 using 1
    · ext i
      rfl
    · norm_num
  refine ⟨k, ?_, hkfrac, ?_⟩
  · filter_upwards [hb, hkn] with i hi hkn0
    exact ⟨hi.1, hkn0⟩
  · apply hform.congr'
    filter_upwards [hdpos, hb] with i hdi hbi
    exact (ratio_mid_formula (d i) (k i) hdi hbi.1).symm

end Contact
