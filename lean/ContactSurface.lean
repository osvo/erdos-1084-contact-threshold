import ContactPrograms

/-!
# From approximately optimal windows to every prescribed size
-/

noncomputable section
namespace Contact
open Finset Filter Topology
open scoped Classical
variable {d n : ℕ}

theorem best_small (hd : 2 ≤ d) (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧
    (1 - ((d:ℝ)+1) / root d n) * optimum d ≤ f d m / m := by
  obtain ⟨m,hm,hmax⟩ := exists_max_image (Icc 1 n) (fun j => f d j / (j : ℝ))
    ⟨n,mem_Icc.mpr ⟨hn,le_rfl⟩⟩
  obtain ⟨hmp,hmn⟩ := mem_Icc.mp hm
  refine ⟨m,hmp,hmn,?_⟩
  have h0 := optimum_nonneg d
  have hfm : 0 ≤ f d m / m := div_nonneg (f_nonneg d m) (Nat.cast_nonneg _)
  have hu := root_pos d hn
  rcases le_total (root d n) ((d:ℝ)+1) with hsmall|hbig
  · apply le_trans _ hfm
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((one_le_div hu).mpr hsmall)) h0
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let R := (root d n-1) / 2
  have hR : 1/2 ≤ R := by unfold R; linarith
  have hR' : 0 ≤ R := by linarith
  have hl := fraction_for_root d hbig (by omega)
  apply (mul_le_mul_of_nonneg_right hl h0).trans
  refine scale_optimum (pow_nonneg (div_nonneg (sub_nonneg.mpr hR) hR') _) hfm ?_
  intro s hs hne
  obtain ⟨z,hp,he⟩ := window_exists s hs hne R hR
  let t := patch s z R
  have ht : Sep t := hs.mono (patch_subset _ _ _)
  have hb := ball_card t ht z R hR' (patch_dist s z R)
  rw [show 2*R+1 = root d n by unfold R; ring, root_pow (by omega)] at hb
  have hmemb : t.card ∈ Icc 1 n := mem_Icc.mpr ⟨card_pos.mpr hp,by exact_mod_cast hb⟩
  exact he.trans ((div_le_div_of_nonneg_right (le_f ht) (Nat.cast_nonneg _)).trans
    (hmax t.card hmemb))

theorem lower_surface (hd : 2 ≤ d) (n : ℕ) :
    optimum d * (n - factor d * surface d n) ≤ f d n := by
  have hd' : 0 < d := by omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [surface_zero hd, f_zero hd']
    obtain ⟨m,hmp,hmn,hbest⟩ := best_small hd hn
    have hmf := (le_div_iff₀ (by positivity : (0:ℝ) < m)).mp hbest
    have hr := ih (n-m) (by omega)
    have hl := fill_loss hd hn (n-m)
    rw [Nat.cast_sub hmn] at hl hr
    have hopt := optimum_nonneg d
    have hf := f_add hd' m (n-m)
    rw [Nat.add_sub_of_le hmn] at hf
    apply le_trans _ hf
    nlinarith only [hmf,hr,mul_le_mul_of_nonneg_left hl hopt]

theorem lower_normalized (hd : 2 ≤ d) (hn : 0 < n) :
    optimum d * (1 - factor d / root d n) ≤ f d n / n := by
  rw [le_div_iff₀ (show (0:ℝ) < n by positivity)]
  have h := lower_surface hd n
  rw [surface_as_div d hn] at h
  calc
    _ = optimum d * ((n:ℝ) - factor d * ((n:ℝ)/root d n)) := by ring
    _ ≤ f d n := h

theorem contact_limit (hd : 2 ≤ d) :
    Tendsto (fun n : ℕ => f d n / n) atTop (𝓝 (optimum d)) := by
  have hd' : 0 < d := by omega
  have he : Tendsto (fun n => factor d / root d n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (root_tendsto hd')
  have hl : Tendsto (fun n => optimum d * (1 - factor d / root d n))
      atTop (𝓝 (optimum d)) := by
    simpa using (tendsto_const_nhds (x := optimum d)).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub he)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn using lower_normalized hd hn
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_le_iff₀ (show (0:ℝ) < n by positivity)).mpr (f_le hd' n)

end Contact
