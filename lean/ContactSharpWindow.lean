import ContactCapWindow
import ContactEstimate

/-!
# Slicing bound for the coefficient and the finite error
-/

noncomputable section
namespace Contact
open Finset MeasureTheory Metric
open scoped Classical
variable {d n k : ℕ}

def width (d : ℕ) : ℝ := 2 * kappa (d-1) / kappa d

def sharpFactor (d : ℕ) : ℝ := (d:ℝ) * (1 + width d) / (d - 1)

theorem volume_pos (d : ℕ) : 0 < kappa d := by
  unfold kappa
  exact ENNReal.toReal_pos_iff.mpr
    ⟨Metric.measure_ball_pos volume (0 : Pt d) (by norm_num), measure_ball_lt_top⟩

theorem width_pos (d : ℕ) : 0 < width d :=
  div_pos (mul_pos (by norm_num) (volume_pos _)) (volume_pos _)

theorem caps_patch (hd : 0 < d) (s : Finset (Pt d))
    (hne : s.Nonempty) (x : ℝ) (hx : 0 < x) :
    ∃ z : Pt d, (patch s z (x/2)).Nonempty ∧
      (1 - width d / x) * density s ≤ density (patch s z (x/2)) := by
  cases d with
  | zero => omega
  | succ m =>
    obtain ⟨z,hz,h⟩ := window_caps s hne (x/2) (by positivity)
    refine ⟨z,hz,?_⟩
    have he : width (m+1) / x = kappa m / (kappa (m+1) * (x/2)) := by
      have hp := volume_pos (m+1)
      simp only [width, Nat.add_sub_cancel]
      field_simp
    rw [he]
    exact h

theorem cap_accuracy (hd : 0 < d) (hk : 1 ≤ k) :
    0 ≤ coefficient d - (program d k : ℝ) ∧
    coefficient d - (program d k : ℝ) ≤ width d / k * coefficient d := by
  rw [coefficient_eq]
  refine ⟨sub_nonneg.mpr (program_le d k),?_⟩
  suffices (1 - width d / k) * optimum d ≤ (program d k : ℝ) by linarith
  rcases le_total (1 - width d / k) 0 with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (optimum_nonneg d)).trans (program_nonneg d k)
  refine scale_optimum h (program_nonneg d k) ?_
  intro s hs hne
  obtain ⟨z,_,hz⟩ := caps_patch hd s hne k (by exact_mod_cast hk)
  exact hz.trans (density_le_program (hs.mono (patch_subset s z (k/2))) z (patch_dist _ _ _))

theorem fill_loss_caps (hd : 2 ≤ d) (hn : 0 < n) (l : ℕ) :
    (1+width d) / root d n * ((n:ℝ)-l) ≤
    sharpFactor d * (surface d n - surface d l) := by
  have h : (1:ℝ) < d := by exact_mod_cast hd
  have hh : 0 < (d:ℝ)-1 := by linarith
  have hu := root_pos d hn
  have hs := tangent hd hn l
  have hb : ((d:ℝ)-1) * ((n:ℝ)-l) ≤
      (d:ℝ) * (surface d n - surface d l) * root d n := by
    nlinarith only [hs,congrArg (fun x : ℝ => (d:ℝ) * x) (surface_mul d hn)]
  have hw := width_pos d
  unfold sharpFactor
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ hu hh]
  nlinarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1+width d)]

theorem best_caps (hd : 2 ≤ d) (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧
    (1 - (1+width d) / root d n) * optimum d ≤ f d m / m := by
  obtain ⟨m,hm,hmax⟩ := exists_max_image (Icc 1 n) (fun j => f d j / (j : ℝ))
    ⟨n,mem_Icc.mpr ⟨hn,le_rfl⟩⟩
  obtain ⟨hmp,hmn⟩ := mem_Icc.mp hm
  refine ⟨m,hmp,hmn,?_⟩
  have h0 := optimum_nonneg d
  have hfm : 0 ≤ f d m / m := div_nonneg (f_nonneg d m) (Nat.cast_nonneg _)
  have hu := root_pos d hn
  rcases le_total (root d n) (1+width d) with hsmall|hbig
  · apply le_trans _ hfm
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((one_le_div hu).mpr hsmall)) h0
  have hw := width_pos d
  let R := (root d n-1) / 2
  have hx : 0 < root d n - 1 := by linarith
  have hR' : 0 ≤ R := by unfold R; positivity
  have hl : 0 ≤ 1 - (1 + width d) / root d n := sub_nonneg.mpr
    ((div_le_one hu).mpr hbig)
  refine scale_optimum hl hfm ?_
  intro s hs hne
  obtain ⟨z,hp,he⟩ := caps_patch (by omega) s hne (root d n - 1) hx
  have hfrac : width d / (root d n-1) ≤ (1+width d)/root d n :=
    (div_le_div_iff₀ hx hu).mpr (by nlinarith)
  have hle := mul_le_mul_of_nonneg_right (sub_le_sub_left hfrac 1) (density_nonneg s)
  let t := patch s z R
  have ht : Sep t := hs.mono (patch_subset _ _ _)
  have hb := ball_card t ht z R hR' (patch_dist s z R)
  rw [show 2*R+1 = root d n by unfold R; ring, root_pow (by omega)] at hb
  have hmemb : t.card ∈ Icc 1 n := mem_Icc.mpr ⟨card_pos.mpr hp,by exact_mod_cast hb⟩
  apply hle.trans
  exact he.trans ((div_le_div_of_nonneg_right (le_f ht) (Nat.cast_nonneg _)).trans
    (hmax t.card hmemb))

theorem lower_caps (hd : 2 ≤ d) (n : ℕ) :
    optimum d * (n - sharpFactor d * surface d n) ≤ f d n := by
  have hd' : 0 < d := by omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [surface_zero hd, f_zero hd']
    obtain ⟨m,hmp,hmn,hbest⟩ := best_caps hd hn
    have hmf := (le_div_iff₀ (by positivity : (0:ℝ) < m)).mp hbest
    have hr := ih (n-m) (by omega)
    have hl := fill_loss_caps hd hn (n-m)
    rw [Nat.cast_sub hmn] at hl hr
    have hopt := optimum_nonneg d
    have hf := f_add hd' m (n-m)
    rw [Nat.add_sub_of_le hmn] at hf
    apply le_trans _ hf
    nlinarith only [hmf,hr,mul_le_mul_of_nonneg_left hl hopt]

theorem contact_estimate_sharp (hd : 2 ≤ d) (hn : 1 ≤ n) :
    coefficient d * ((n:ℝ) - (d:ℝ) * (1 + 2 * kappa (d-1) / kappa d) / (d - 1) *
      (n:ℝ) ^ (1 - (d:ℝ)⁻¹)) ≤ (pairMaximum d n : ℝ) ∧
    (pairMaximum d n : ℝ) ≤ coefficient d * n - (min d n : ℕ) := by
  rw [pairMaximum_eq (by omega),coefficient_eq]
  exact ⟨lower_caps hd n,strict_upper (by omega) hn⟩

theorem effective_interval_sharp (hd : 2 ≤ d) (hn : 1 ≤ n) (hk : d < k) :
    (program d k : ℝ) * max 0 ((n:ℝ) - sharpFactor d * surface d n) ≤ (pairMaximum d n : ℝ) ∧
    (pairMaximum d n : ℝ) ≤
      (program d k : ℝ) / (1 - (d:ℝ)/k) * n - (min d n : ℕ) := by
  rw [pairMaximum_eq (by omega)]
  obtain ⟨hl,hu⟩ := program_sandwich d (show 1 ≤ k by omega)
  constructor
  · rcases le_total ((n:ℝ) - sharpFactor d * surface d n) 0 with h|h
    · rw [max_eq_left h,mul_zero]
      exact f_nonneg d n
    rw [max_eq_right h]
    exact (mul_le_mul_of_nonneg_right hu h).trans (lower_caps hd n)
  · have hp : 0 < 1 - (d:ℝ)/k := sub_pos.mpr
      ((div_lt_one (by exact_mod_cast (show 0 < k by omega) : 0 < (k:ℝ))).mpr (by exact_mod_cast hk))
    have ha := (le_div_iff₀' hp).mpr hl
    exact (strict_upper (by omega) hn).trans
      (sub_le_sub (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n)) le_rfl)

end Contact
