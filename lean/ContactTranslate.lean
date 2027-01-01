import ContactBasic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
The minimum-norm translation argument for the cross-contact bridge.
No separation assumption is required for the finite set.
-/

namespace Contact
open Finset
open scoped Classical
open scoped Topology
noncomputable section

private def Feasible {d : ℕ} (s : Finset (Pt d)) (t : Pt d) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, 1 ≤ dist (x + t) y

private lemma exists_feasible {d : ℕ} (hd : 0 < d) (s : Finset (Pt d))
    (hne : s.Nonempty) : ∃ t : Pt d, Feasible s t := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let M : ℝ := s.sup' hne (fun x => ‖x‖)
  have hM : ∀ x ∈ s, ‖x‖ ≤ M := by
    intro x hx
    exact Finset.le_sup' (fun x => ‖x‖) hx
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ hne.choose_spec)
  obtain ⟨t, ht⟩ := exists_norm_eq (Pt d) (show 0 ≤ 2 * M + 2 by positivity)
  refine ⟨t, ?_⟩
  intro x hx y hy
  have hxy : ‖x - y‖ ≤ 2 * M := by
    calc
      ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 2 * M := by linarith [hM x hx, hM y hy]
  have heq : t = (x + t - y) - (x - y) := by abel
  have htri := norm_sub_le (x + t - y) (x - y)
  rw [← heq, ht] at htri
  rw [dist_eq_norm]
  linarith

private lemma feasible_closed {d : ℕ} (s : Finset (Pt d)) :
    IsClosed {t : Pt d | Feasible s t} := by
  have hp (x y : Pt d) : IsClosed {t : Pt d | 1 ≤ dist (x + t) y} := by
    exact isClosed_le continuous_const (by fun_prop)
  have h := isClosed_iInter (fun x : Pt d => isClosed_iInter (fun y : Pt d =>
    isClosed_iInter (fun (_ : x ∈ s) => isClosed_iInter (fun (_ : y ∈ s) => hp x y))))
  convert h using 1
  ext t
  simp only [Set.mem_iInter, Feasible]
  constructor
  · intro ht x y hx hy
    exact ht x hx y hy
  · intro ht x hx y hy
    exact ht x y hx hy

private lemma exists_min_feasible {d : ℕ} (hd : 0 < d) (s : Finset (Pt d))
    (hne : s.Nonempty) :
    ∃ t : Pt d, Feasible s t ∧ ∀ u : Pt d, Feasible s u → ‖t‖ ≤ ‖u‖ := by
  obtain ⟨t₀, ht₀⟩ := exists_feasible hd s hne
  let K : Set (Pt d) := {t | Feasible s t ∧ ‖t‖ ≤ ‖t₀‖}
  have hKclosed : IsClosed K := (feasible_closed s).inter (isClosed_le continuous_norm continuous_const)
  have hKsub : K ⊆ Metric.closedBall 0 ‖t₀‖ := by
    intro t ht
    simpa [Metric.mem_closedBall, dist_zero_left] using ht.2
  have hKcompact : IsCompact K :=
    (isCompact_closedBall (0 : Pt d) ‖t₀‖).of_isClosed_subset hKclosed hKsub
  obtain ⟨t, htK, hmin⟩ := hKcompact.exists_isMinOn ⟨t₀, ht₀, le_refl _⟩
    continuous_norm.continuousOn
  refine ⟨t, htK.1, ?_⟩
  intro u hu
  by_cases hu0 : ‖u‖ ≤ ‖t₀‖
  · exact hmin ⟨hu, hu0⟩
  · exact (hmin ⟨ht₀, le_refl _⟩).trans (le_of_lt (lt_of_not_ge hu0))

private lemma norm_sq_smul_add {d : ℕ} (a b : ℝ) (t v : Pt d) :
    ‖a • t + b • v‖ ^ 2 = a ^ 2 * ‖t‖ ^ 2 + 2 * a * b * inner ℝ t v + b ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs, starRingEnd_apply, star_trivial]
  ring

private def perturb {d : ℕ} (t v : Pt d) (e : ℝ) : Pt d :=
  t + (-(e ^ 2)) • t + e • v

private lemma norm_sq_perturb {d : ℕ} (t v h : Pt d) (e : ℝ) :
    ‖h + ((-(e ^ 2)) • t + e • v)‖ ^ 2 =
      ‖h‖ ^ 2 - 2 * e ^ 2 * inner ℝ h t + 2 * e * inner ℝ h v +
      e ^ 4 * ‖t‖ ^ 2 - 2 * e ^ 3 * inner ℝ t v + e ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sq_smul_add, inner_add_right, inner_smul_right,
    inner_smul_right]
  ring

private lemma perturb_norm_lt {d : ℕ} (t v : Pt d) (e : ℝ)
    (hT : 1 < ‖t‖) (hV : ‖v‖ ^ 2 = ‖t‖ ^ 2 + ‖t‖)
    (hA : inner ℝ t v ≤ 0) (he : 0 < e)
    (heSmall : e ^ 2 * ‖t‖ < ‖t‖ - 1) : ‖perturb t v e‖ < ‖t‖ := by
  have he2 : 0 < e ^ 2 := sq_pos_of_pos he
  have heOne : e ^ 2 < 1 := by nlinarith [mul_lt_mul_of_pos_right heSmall (show 0 < (‖t‖)⁻¹ by positivity)]
  have hcross : 2 * e * (1 - e ^ 2) * inner ℝ t v ≤ 0 := by
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hA
  have hgap : 0 < e ^ 2 * ‖t‖ * (‖t‖ - 1 - e ^ 2 * ‖t‖) := by
    apply mul_pos
    · exact mul_pos he2 (by linarith)
    · linarith
  have hsq := norm_sq_perturb t v t e
  have hu : perturb t v e = t + ((-(e ^ 2)) • t + e • v) := by
    simp only [perturb, add_assoc]
  rw [hu] at *
  rw [real_inner_self_eq_norm_sq, hV] at hsq
  have heq : ‖t + ((-(e ^ 2)) • t + e • v)‖ ^ 2 =
      ‖t‖ ^ 2 - e ^ 2 * ‖t‖ * (‖t‖ - 1 - e ^ 2 * ‖t‖) +
      2 * e * (1 - e ^ 2) * inner ℝ t v := by
    calc
      _ = ‖t‖ ^ 2 - 2 * e ^ 2 * ‖t‖ ^ 2 + 2 * e * inner ℝ t v +
          e ^ 4 * ‖t‖ ^ 2 - 2 * e ^ 3 * inner ℝ t v +
          e ^ 2 * (‖t‖ ^ 2 + ‖t‖) := hsq
      _ = _ := by ring
  nlinarith [norm_nonneg (t + ((-(e ^ 2)) • t + e • v))]

private lemma perturb_contact {d : ℕ} (t v h : Pt d) (e : ℝ)
    (hT : 1 < ‖t‖) (hV : ‖v‖ ^ 2 = ‖t‖ ^ 2 + ‖t‖)
    (hA : inner ℝ t v ≤ 0) (he : 0 < e)
    (hh : ‖h‖ = 1) (horth : inner ℝ h v = 0) :
    1 ≤ ‖h + ((-(e ^ 2)) • t + e • v)‖ := by
  have hinner : inner ℝ h t ≤ ‖t‖ := by
    simpa [hh] using real_inner_le_norm h t
  have h₁ : 0 ≤ e ^ 2 * (‖t‖ ^ 2 - ‖t‖) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  have h₂ : 0 ≤ 2 * e ^ 2 * (‖t‖ - inner ℝ h t) := by positivity
  have h₃ : 0 ≤ e ^ 4 * ‖t‖ ^ 2 := by positivity
  have h₄ : 0 ≤ -(2 * e ^ 3 * inner ℝ t v) := by
    have : 0 ≤ e ^ 3 := by positivity
    nlinarith [mul_nonpos_of_nonneg_of_nonpos this hA]
  have hsq := norm_sq_perturb t v h e
  rw [hh, horth, hV] at hsq
  have hnorm := norm_nonneg (h + ((-(e ^ 2)) • t + e • v))
  nlinarith

private lemma exists_perturb_feasible {d : ℕ} (s : Finset (Pt d)) (t v : Pt d)
    (ht : Feasible s t) (hT : 1 < ‖t‖)
    (hV : ‖v‖ ^ 2 = ‖t‖ ^ 2 + ‖t‖)
    (hA : inner ℝ t v ≤ 0)
    (horth : ∀ x ∈ s, ∀ y ∈ s, dist (x + t) y = 1 → inner ℝ (x + t - y) v = 0) :
    ∃ u : Pt d, Feasible s u ∧ ‖u‖ < ‖t‖ := by
  let B := s.product s
  have hcont : Continuous (perturb t v) := by
    unfold perturb
    fun_prop
  have hzero : perturb t v 0 = t := by simp [perturb]
  have hInactive : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ p ∈ B,
      dist (p.1 + t) p.2 ≠ 1 → 1 < dist (p.1 + perturb t v e) p.2 := by
    apply (Filter.eventually_all_finset B).2
    intro p hp
    by_cases hact : dist (p.1 + t) p.2 = 1
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (h hact))
    · have hle : 1 ≤ dist (p.1 + t) p.2 := ht p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2
      have hlt : 1 < dist (p.1 + t) p.2 := lt_of_le_of_ne hle (Ne.symm hact)
      have hlocal : ContinuousAt (fun e : ℝ => dist (p.1 + perturb t v e) p.2) 0 := by
        fun_prop
      have hh := hlocal.eventually (eventually_gt_nhds (by simpa [hzero] using hlt))
      exact hh.mono (by intro e he _; exact he)
  have hsmall : ∀ᶠ e in 𝓝 (0 : ℝ), e ^ 2 * ‖t‖ < ‖t‖ - 1 := by
    have hc : ContinuousAt (fun e : ℝ => e ^ 2 * ‖t‖) 0 := by fun_prop
    have hbound : (0:ℝ) < ‖t‖ - 1 := by linarith
    have hb : (fun e : ℝ => e ^ 2 * ‖t‖) 0 < ‖t‖ - 1 := by simpa using hbound
    have hh := hc.eventually (eventually_lt_nhds hb)
    exact hh
  have hgood : ∀ᶠ e in 𝓝[>] (0 : ℝ),
      0 < e ∧ e ^ 2 * ‖t‖ < ‖t‖ - 1 ∧
        ∀ p ∈ B, dist (p.1 + t) p.2 ≠ 1 → 1 < dist (p.1 + perturb t v e) p.2 := by
    filter_upwards [self_mem_nhdsWithin,
      hsmall.filter_mono nhdsWithin_le_nhds,
      hInactive.filter_mono nhdsWithin_le_nhds] with e he heSmall heInactive
    exact ⟨he, heSmall, heInactive⟩
  obtain ⟨e, he, heSmall, heInactive⟩ := hgood.exists
  refine ⟨perturb t v e, ?_, perturb_norm_lt t v e hT hV hA he heSmall⟩
  intro x hx y hy
  by_cases hact : dist (x + t) y = 1
  · have hh : ‖x + t - y‖ = 1 := by simpa [dist_eq_norm] using hact
    have horthxy := horth x hx y hy hact
    have hgeom := perturb_contact t v (x + t - y) e hT hV hA he hh horthxy
    have heq : x + perturb t v e - y =
        (x + t - y) + ((-(e ^ 2)) • t + e • v) := by
      unfold perturb
      abel
    simpa [dist_eq_norm, heq] using hgeom
  · exact (heInactive (x, y) (mem_product.mpr ⟨hx, hy⟩) hact).le

private def activePairs {d : ℕ} (s : Finset (Pt d)) (t : Pt d) :
    Finset (Pt d × Pt d) :=
  (s.product s).filter (fun p => dist (p.1 + t) p.2 = 1)

private lemma active_span_top {d : ℕ} (s : Finset (Pt d)) (t : Pt d)
    (ht : Feasible s t) (hmin : ∀ u : Pt d, Feasible s u → ‖t‖ ≤ ‖u‖)
    (hT : 1 < ‖t‖) :
    Submodule.span ℝ ((activePairs s t).image (fun p => p.1 + t - p.2) : Set (Pt d)) = ⊤ := by
  let A := activePairs s t
  let V := A.image (fun p => p.1 + t - p.2)
  let K := Submodule.span ℝ (V : Set (Pt d))
  change K = ⊤
  by_contra hK
  have hKorth : Kᗮ ≠ ⊥ := by
    intro hbot
    exact hK ((Submodule.orthogonal_eq_bot_iff).mp hbot)
  obtain ⟨w, hwK, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKorth
  let w' : Pt d := if inner ℝ t w ≤ 0 then w else -w
  have hw'K : w' ∈ Kᗮ := by
    dsimp [w']
    split_ifs with h
    · exact hwK
    · exact (Kᗮ).neg_mem hwK
  have hw'norm : ‖w'‖ = ‖w‖ := by
    dsimp [w']
    split_ifs <;> simp
  have hw'ne : w' ≠ 0 := by
    intro heq
    apply hwne
    have : ‖w‖ = 0 := by simp [← hw'norm, heq]
    exact norm_eq_zero.mp this
  have hw'A : inner ℝ t w' ≤ 0 := by
    dsimp [w']
    split_ifs with h
    · exact h
    · simp only [inner_neg_right]
      exact neg_nonpos.mpr (le_of_not_ge h)
  let u : Pt d := (‖w'‖⁻¹ : ℝ) • w'
  have huK : u ∈ Kᗮ := (Kᗮ).smul_mem _ hw'K
  have huNorm : ‖u‖ = 1 := by
    change ‖(‖w'‖⁻¹ : ℝ) • w'‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw'ne)
  have huA : inner ℝ t u ≤ 0 := by
    rw [show inner ℝ t u = ‖w'‖⁻¹ * inner ℝ t w' by simp [u, inner_smul_right]]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hw'A
  let a : ℝ := Real.sqrt (‖t‖ ^ 2 + ‖t‖)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = ‖t‖ ^ 2 + ‖t‖ := Real.sq_sqrt (by positivity)
  let v : Pt d := a • u
  have hvK : v ∈ Kᗮ := (Kᗮ).smul_mem _ huK
  have hvNorm : ‖v‖ ^ 2 = ‖t‖ ^ 2 + ‖t‖ := by
    simp only [v, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0, huNorm, mul_one]
    exact ha2
  have hvA : inner ℝ t v ≤ 0 := by
    rw [show inner ℝ t v = a * inner ℝ t u by simp [v, inner_smul_right]]
    exact mul_nonpos_of_nonneg_of_nonpos ha0 huA
  have hvOrth : ∀ x ∈ s, ∀ y ∈ s,
      dist (x + t) y = 1 → inner ℝ (x + t - y) v = 0 := by
    intro x hx y hy hact
    have hpair : (x, y) ∈ A := by
      simp [A, activePairs, hx, hy, hact]
    have hvec : x + t - y ∈ K :=
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(x, y), hpair, rfl⟩))
    exact (Submodule.mem_orthogonal K v).mp hvK _ hvec
  obtain ⟨z, hz, hzt⟩ := exists_perturb_feasible s t v ht hT hvNorm hvA hvOrth
  exact (not_lt_of_ge (hmin z hz)) hzt

theorem translation_bridge {d : ℕ} (hd : 0 < d) (s : Finset (Pt d))
    (hne : s.Nonempty) :
    ∃ t : Pt d, (∀ x ∈ s, ∀ y ∈ s, 1 ≤ dist (x + t) y) ∧
      (↑(min d s.card) : ℝ) ≤ ∑ x ∈ s, ∑ y ∈ s, bond (x + t) y := by
  obtain ⟨t, ht, hmin⟩ := exists_min_feasible hd s hne
  refine ⟨t, ht, ?_⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have hT : 1 ≤ ‖t‖ := by
    have hh := ht x₀ hx₀ x₀ hx₀
    have heq : x₀ + t - x₀ = t := by abel
    simpa [dist_eq_norm, heq] using hh
  by_cases hT1 : ‖t‖ = 1
  · have hbond (x : Pt d) : bond (x + t) x = 1 := by
      have heq : x + t - x = t := by abel
      simp [bond, dist_eq_norm, heq, hT1]
    have hdiag : (s.card : ℝ) ≤ ∑ x ∈ s, ∑ y ∈ s, bond (x + t) y := by
      calc
        (s.card : ℝ) = ∑ x ∈ s, (1 : ℝ) := by simp
        _ = ∑ x ∈ s, bond (x + t) x := by
          apply sum_congr rfl
          intro x hx
          exact (hbond x).symm
        _ ≤ ∑ x ∈ s, ∑ y ∈ s, bond (x + t) y := by
          apply sum_le_sum
          intro x hx
          exact single_le_sum (fun y hy => bond_nonneg (x + t) y) hx
    exact (Nat.cast_le.mpr (Nat.min_le_right d s.card)).trans hdiag
  · have hTgt : 1 < ‖t‖ := lt_of_le_of_ne hT (Ne.symm hT1)
    let A := activePairs s t
    let V := A.image (fun p => p.1 + t - p.2)
    have hspan : Submodule.span ℝ (V : Set (Pt d)) = ⊤ := active_span_top s t ht hmin hTgt
    have hcard : d ≤ A.card := by
      calc
        d = Module.finrank ℝ (Pt d) := finrank_euclideanSpace_fin.symm
        _ = Module.finrank ℝ (Submodule.span ℝ (V : Set (Pt d))) := by rw [hspan, finrank_top]
        _ ≤ V.card := by simpa [Set.finrank] using finrank_span_finset_le_card (R := ℝ) V
        _ ≤ A.card := card_image_le
    have hsum : (∑ x ∈ s, ∑ y ∈ s, bond (x + t) y) = (A.card : ℝ) := by
      calc
        (∑ x ∈ s, ∑ y ∈ s, bond (x + t) y) =
            ∑ p ∈ s.product s, bond (p.1 + t) p.2 :=
          (Finset.sum_product' s s (fun x y => bond (x + t) y)).symm
        _ = ∑ p ∈ s.product s, if dist (p.1 + t) p.2 = 1 then (1 : ℝ) else 0 := rfl
        _ = (A.card : ℝ) := by rw [Finset.sum_boole]; rfl
    rw [hsum]
    exact Nat.cast_le.mpr ((Nat.min_le_left d s.card).trans hcard)

end
end Contact
