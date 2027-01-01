import ContactCapCore
import Mathlib.Tactic

noncomputable section
namespace Contact
open MeasureTheory Metric Module

private theorem aligned_basis {m : ℕ} (x y : Pt (m+1)) (hxy : dist x y = 1) :
    ∃ b : OrthonormalBasis (Fin (m+1)) ℝ (Pt (m+1)),
      b.repr (y-x) = axis m := by
  let v : Pt (m+1) := y-x
  have hv : ‖v‖ = 1 := by simpa [v, dist_eq_norm, norm_sub_rev] using hxy
  let s : Set (Fin (m+1)) := {Fin.last m}
  have : Subsingleton s := ⟨by
    intro i j
    apply Subtype.ext
    have hi : i.1 = Fin.last m := by simpa only [s, Set.mem_singleton_iff] using i.2
    have hj : j.1 = Fin.last m := by simpa only [s, Set.mem_singleton_iff] using j.2
    exact hi.trans hj.symm⟩
  have hon : Orthonormal ℝ (s.domRestrict (fun _ => v)) := by
    rw [orthonormal_subsingleton_iff]
    intro i
    simpa using hv
  have hdim : finrank ℝ (Pt (m+1)) = Fintype.card (Fin (m+1)) := by simp
  obtain ⟨b, hb⟩ :=
    Orthonormal.exists_orthonormalBasis_extension_of_card_eq hdim hon
  refine ⟨b, ?_⟩
  have hbv : b (Fin.last m) = v := hb _ (by simp [s])
  change b.repr v = axis m
  rw [← hbv]
  simp [axis]

theorem overlap_caps {m : ℕ} (x y : Pt (m+1)) (R : ℝ)
    (hR : 0 < R) (hxy : dist x y = 1) :
    volume.real (ball (0 : Pt (m+1)) R) - kappa m * R^m ≤
      volume.real (ball x R ∩ ball y R) := by
  obtain ⟨b, hb⟩ := aligned_basis x y hxy
  let T : Pt (m+1) → Pt (m+1) := fun z => b.repr (z-x)
  have htrans : MeasurePreserving (fun z : Pt (m+1) => z-x)
      (volume : Measure (Pt (m+1))) volume := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure (Pt (m+1))) (-x))
  have hT : MeasurePreserving T (volume : Measure (Pt (m+1))) volume := by
    exact b.repr.measurePreserving.comp htrans
  have hdistx (z : Pt (m+1)) : dist (T z) (0 : Pt (m+1)) = dist z x := by
    simpa only [T, dist_eq_norm, sub_zero, map_sub] using b.repr.norm_map (z-x)
  have hdisty (z : Pt (m+1)) : dist (T z) (axis m) = dist z y := by
    rw [← hb]
    simpa only [T, dist_eq_norm, ← map_sub, sub_sub_sub_cancel_right] using
      b.repr.norm_map (z-y)
  have hpre : T ⁻¹' (ball (0 : Pt (m+1)) R ∩ ball (axis m) R) =
      ball x R ∩ ball y R := by
    ext z
    simp only [Set.mem_preimage, Set.mem_inter_iff, mem_ball]
    rw [hdistx, hdisty]
  have hm := hT.measure_preimage
    ((measurableSet_ball.inter measurableSet_ball).nullMeasurableSet
      : NullMeasurableSet (ball (0 : Pt (m+1)) R ∩ ball (axis m) R) volume)
  rw [hpre] at hm
  have hmr : volume.real (ball x R ∩ ball y R) =
      volume.real (ball (0 : Pt (m+1)) R ∩ ball (axis m) R) := by
    exact congrArg ENNReal.toReal hm
  rw [hmr]
  exact cap_real R hR

theorem overlap_caps_of_pos_dim {d : ℕ} (hd : 0 < d) (x y : Pt d) (R : ℝ)
    (hR : 0 < R) (hxy : dist x y = 1) :
    volume.real (ball (0 : Pt d) R) - kappa (d-1) * R^(d-1) ≤
      volume.real (ball x R ∩ ball y R) := by
  cases d with
  | zero => omega
  | succ m => simpa [Nat.succ_eq_add_one] using overlap_caps x y R hR hxy

end Contact
