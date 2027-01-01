import ContactBasic
import ContactSpectralBound
import ContactSpectralConstraints

/-! Exact spectral properties of a weighted squared-distance contact matrix. -/

set_option maxHeartbeats 1000000

noncomputable section
namespace Contact
open Finset Matrix
open scoped Classical

theorem contact_spectrum {n d k : ℕ} (p : Fin n → Pt d)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, A i j = if i = j then 0 else dist (p i) (p j) ^ 2 - 1)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hk : k ≤ (Finset.univ.filter fun i => w i = 1).card)
    (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ i j, B i j = w i * A i j * w j)
    (hnn : ∀ i j, 0 ≤ B i j)
    (T : ℝ) (hT : ∀ i, (∑ j, B i j) ≤ T) :
    ∃ e : Fin n → ℝ,
      (∑ i, e i) = 0 ∧
      (∑ i, e i ^ 2) = (∑ i, ∑ j, (B i j)^2) ∧
      (0 ≤ ∑ i, e i ^ 3) ∧
      (∀ i, e i ≤ T) ∧
      (Finset.univ.filter fun i => e i < 0).card ≤ d+1 ∧
      (Finset.univ.filter fun i => 1 < e i).card ≤ 1 ∧
      k ≤ (Finset.univ.filter fun i => 1 ≤ e i).card + (d+1) := by
  have hAsym : ∀ i j, A i j = A j i := by
    intro i j
    rw [hA i j, hA j i]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij, Ne.symm hij, dist_comm]
  have hBsym : ∀ i j, B i j = B j i := by
    intro i j
    rw [hB i j, hB j i, ← hAsym i j]
    ring
  have hBherm : B.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
    intro i j
    exact hBsym j i
  have hdiag : ∀ i, B i i = 0 := by
    intro i
    simp [hB, hA]
  let e : Fin n → ℝ := hBherm.eigenvalues
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have htrace : B.trace = 0 := by simp [Matrix.trace, hdiag]
    simpa only [e] using hBherm.trace_eq_sum_eigenvalues ▸ htrace
  · exact (spectral_trace_pow B hBherm 2).symm.trans
      (trace_sq_eq_sum_entries_sq B hBsym)
  · rw [← spectral_trace_pow B hBherm 3]
    exact trace_cube_nonneg B hnn
  · exact eigen_le_row_bound B hBherm hdiag hnn T hT
  · have h := negative_eigenvalue_card_le_finrank B hBherm
      (weightedConstraints p w)
      (weighted_quad_nonneg_of_constraints p A B hA w hB)
    simpa only [e, weightedConstraints_finrank p w] using h
  · have h := above_one_card_le_finrank B hBherm (weightedSum p w) (by
      intro x hx
      apply weighted_quad_le_norm p A B hA w hw hB x
      simpa only [weightedSum_apply] using hx)
    simpa only [e, Module.finrank_self] using h
  · let s : Finset (Fin n) := Finset.univ.filter fun i => w i = 1
    let low : Finset (Fin n) := Finset.univ.filter fun i => e i < 1
    let high : Finset (Fin n) := Finset.univ.filter fun i => 1 ≤ e i
    have hlow := below_one_card_le_finrank B hBherm
      (combinedConstraints p w s) (by
        intro x hx
        have hwx : weightedConstraints p w x = 0 :=
          combinedConstraints_weighted_zero p w s x hx
        have hunit : ∀ i, x i ≠ 0 → w i = 1 := by
          intro i hxi
          by_contra hwi
          have hi : i ∉ s := by
            simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hwi
          exact hxi (combinedConstraints_outside_zero p w s x hx i hi)
        exact (weighted_quad_eq_norm_of_constraints_unit p A B hA w hB x hwx hunit).ge)
    have hlow' : low.card ≤ n - s.card + (d + 1) := by
      simpa only [low, e, combinedConstraints_finrank p w s] using hlow
    have hpartition : low.card + high.card = n := by
      have hcomp : lowᶜ = high := by
        ext i
        simp [low, high, not_lt]
      have hcard := Finset.card_add_card_compl low
      rw [hcomp] at hcard
      simpa using hcard
    have hsle : s.card ≤ n := by
      have hss : s ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
      simpa [s] using Finset.card_le_card hss
    have hkle : k ≤ s.card := hk
    change k ≤ high.card + (d + 1)
    omega

end Contact
