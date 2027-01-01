import ContactCatalog
import ContactPowers

/-!
# Explicit accuracy and convergence of the rational window values
-/

noncomputable section
namespace Contact
open Filter Topology Finset
open scoped Classical
variable {d k : ℕ}

theorem patch_dist (s : Finset (Pt d)) (z : Pt d) (R : ℝ) :
    ∀ x ∈ patch s z R, dist x z ≤ R :=
  fun _ hx => (mem_filter.mp hx).2.le

theorem lower_program (d : ℕ) (hk : 1 ≤ k) :
    (((k:ℝ)-1) / k)^d * optimum d ≤ (program d k : ℝ) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  refine scale_optimum (pow_nonneg (div_nonneg (by linarith) hk0.le) _)
    (program_nonneg d k) ?_
  intro s hs hne
  obtain ⟨z,_,hz⟩ := window_exists s hs hne (k/2) (by linarith)
  rw [show ((k:ℝ)/2 - 1/2)/(k/2) = ((k:ℝ)-1)/k by field_simp] at hz
  exact hz.trans (density_le_program (hs.mono (patch_subset s z (k/2))) z (patch_dist _ _ _))

theorem program_sandwich (d : ℕ) (hk : 1 ≤ k) :
    (1 - (d:ℝ)/k) * optimum d ≤ (program d k : ℝ) ∧
      (program d k : ℝ) ≤ optimum d :=
  ⟨(mul_le_mul_of_nonneg_right (fraction_estimate (by exact_mod_cast hk : 1 ≤ (k:ℝ)) _)
    (optimum_nonneg d)).trans (lower_program d hk), program_le d k⟩

theorem program_error (d : ℕ) (hk : 1 ≤ k) :
    0 ≤ optimum d - (program d k : ℝ) ∧
    optimum d - (program d k : ℝ) ≤ (d:ℝ) / k * optimum d := by
  obtain ⟨hl,hu⟩ := program_sandwich d hk
  exact ⟨sub_nonneg.mpr hu, by linarith⟩

theorem programs_tendsto (d : ℕ) :
    Tendsto (fun k => (program d k : ℝ)) atTop (𝓝 (optimum d)) := by
  have h0 : Tendsto (fun k : ℕ => (d:ℝ)/k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun k : ℕ => (1 - (d:ℝ)/k) * optimum d) atTop (𝓝 (optimum d)) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub h0).mul
      (tendsto_const_nhds (x := optimum d))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with k hk using (program_sandwich d hk).1
  · exact Eventually.of_forall (program_le d)

theorem optimum_eq_sup (d : ℕ) :
    optimum d = ⨆ k : ℕ, (program d k : ℝ) := by
  have hbas : BddAbove (Set.range (fun k => (program d k : ℝ))) := by
    refine ⟨optimum d, ?_⟩
    rintro _ ⟨k,rfl⟩
    exact program_le d k
  refine le_antisymm ?_ (ciSup_le (program_le d))
  exact le_of_tendsto (programs_tendsto d) (Eventually.of_forall (fun k => le_ciSup hbas k))

end Contact
