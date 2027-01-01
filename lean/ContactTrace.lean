import ContactMoments

/-!
# Bounding the sum of squares of the eigenvalues
-/

noncomputable section
namespace Contact.Moments
open Finset
open scoped Classical

theorem spectrum_bound {n k r : ℕ} {T z : ℝ} (e : Fin n → ℝ)
    (hr : 0 < r) (hk : 2*r < k) (hT : 0 < T)
    (hz : 0 ≤ z) (hc : (r:ℝ)*k*(k-r) ≤ z^3 * (k-2*(r:ℝ))^2)
    (he : (∑ i, e i) = 0) (h3 : 0 ≤ ∑ i, e i^3)
    (ht : ∀ i, e i ≤ T)
    (hn : (univ.filter fun i => e i < 0).card ≤ r)
    (hp : (univ.filter fun i => 1 < e i).card ≤ 1)
    (hu : k ≤ (univ.filter fun i => 1 ≤ e i).card + r) :
    (∑ i, e i^2) ≤ (1+z)*T^2 := by
  let a := univ.filter fun i => e i < 0
  let b := univ.filter fun i => ¬ e i < 0
  let c := univ.filter fun i => 1 ≤ e i
  let u := ∑ i ∈ b, e i
  let Q := ∑ i ∈ a, (-e i)^2
  have hnon : ∀ i ∈ a, 0 ≤ -e i := fun i hi => neg_nonneg.mpr (mem_filter.mp hi).2.le
  have hpos : ∀ i ∈ b, 0 ≤ e i := fun i hi => not_lt.mp (mem_filter.mp hi).2
  have hup : 0 ≤ u := sum_nonneg hpos
  have hu' : (k:ℝ) - r ≤ u := by
    have hm : (k:ℝ) ≤ (c.card:ℝ)+r := by exact_mod_cast hu
    have hcb : c ⊆ b := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,not_lt.mpr (zero_le_one.trans (mem_filter.mp hi).2)⟩
    calc
      _ ≤ (c.card:ℝ) := by linarith
      _ = ∑ _i ∈ c, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ c, e i := sum_le_sum fun _ hi => (mem_filter.mp hi).2
      _ ≤ u := sum_le_sum_of_subset_of_nonneg hcb (fun i hi _ => hpos i hi)
  have splitSum (g : Fin n → ℝ) : (∑ i ∈ a, g i) + (∑ i ∈ b, g i) = ∑ i, g i :=
    sum_filter_add_sum_filter_not _ (fun i => e i < 0) _
  have hneg : (∑ i ∈ a, -e i) = u := by
    rw [sum_neg_distrib]
    unfold u
    linarith only [splitSum e,he]
  have hQ : u^2 ≤ (r:ℝ) * Q := by
    have h := sum_sq a (fun i => -e i)
    rw [hneg] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn)
      (sum_nonneg fun _ _ => sq_nonneg _))
  have hL : Q^2 ≤ u*(T^3+u) := by
    have h := moments a (fun i => -e i) hnon
    rw [hneg] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hup)
    have hneg3 : (∑ i ∈ a, (-e i)^3) = -(∑ i ∈ a, (e i)^3) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [hneg3]
    have hle : (∑ i ∈ b, (e i)^3) ≤ T^3 + u := positive_part e hT ht hp 3 (by decide)
    linarith only [splitSum (fun i => e i^3),h3,hle]
  have hsum := scalar (by exact_mod_cast hr : 0 < (r:ℝ))
    (by exact_mod_cast hk : 2*(r:ℝ) < k) hT hz hc hu' hQ hL
  have hsq : (∑ i ∈ a, (e i)^2) = Q := sum_congr rfl fun i _ => (neg_sq _).symm
  have hle : (∑ i ∈ b, (e i)^2) ≤ T^2 + u := positive_part e hT ht hp 2 (by decide)
  linarith only [splitSum (fun i => e i^2),hsq,hle,hsum]

end Contact.Moments
