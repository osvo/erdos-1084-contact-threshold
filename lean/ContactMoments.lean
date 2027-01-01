import ContactBasic
import Mathlib.Tactic

/-!
# A trace inequality for the weighted matrix of excess squared distances
-/

noncomputable section
namespace Contact.Moments
open Finset
open scoped Classical
variable {n : ℕ} {T z k r u Q : ℝ}

theorem scalar (hr : 0 < r) (hk : 2*r < k) (hT : 0 < T)
    (hz : 0 ≤ z) (hc : r*k*(k-r) ≤ z^3 * (k-2*r)^2)
    (hu : k-r ≤ u) (hQ : u^2 ≤ r*Q) (hL : Q^2 ≤ u*(T^3+u)) :
    Q+u ≤ z*T^2 := by
  have ha : 0 < k-r := by linarith
  have hb : 0 < k-2*r := by linarith
  have hp : 0 < u := by linarith
  have kp : 0 < k := by linarith
  have h0 : (k-r)*u ≤ r*Q :=
    (show (k-r)*u ≤ u^2 by rw [sq]; gcongr).trans hQ
  have hg : 0 < Q-u := by
    apply pos_of_mul_pos_right _ hr.le
    nlinarith only [h0, mul_pos hb hp]
  have hh : 0 < Q+u := by linarith
  have h1 : (k-2*r)*u^2 ≤ r*(k-r)*(Q-u) := by
    nlinarith only [mul_le_mul_of_nonneg_left hQ ha.le,
      mul_le_mul_of_nonneg_left hu (mul_pos hr hp).le]
  have h2 : (k-2*r)*(Q+u) ≤ k*(Q-u) := by linarith only [h0]
  have h3 : (k-2*r)^2 * u^2 * (Q+u) ≤ z^3 * (k-2*r)^2 * (Q-u)^2 := by
    calc
      _ = ((k-2*r)*u^2) * ((k-2*r)*(Q+u)) := by ring
      _ ≤ (r*(k-r)*(Q-u)) * (k*(Q-u)) := by gcongr
      _ = r*k*(k-r)*(Q-u)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have h4 : (Q-u)*(Q+u) ≤ u*T^3 := by linarith only [hL]
  have h5 := pow_le_pow_left₀ (mul_pos hg hh).le h4 2
  apply (pow_le_pow_iff_left₀ hh.le (by positivity : 0 ≤ z*T^2) (by decide : 3 ≠ 0)).mp
  apply (mul_le_mul_iff_of_pos_left (by positivity : 0 < (k-2*r)^2 * (Q-u)^2)).mp
  calc
    _ = ((Q-u)*(Q+u))^2 * ((k-2*r)^2*(Q+u)) := by ring
    _ ≤ (u*T^3)^2 * ((k-2*r)^2*(Q+u)) := mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = ((k-2*r)^2 * u^2 * (Q+u)) * T^6 := by ring
    _ ≤ (z^3 * (k-2*r)^2 * (Q-u)^2) * T^6 := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

theorem sum_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) a

theorem moments {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, (a i)^2)^2 ≤ (∑ i ∈ s, a i) * ∑ i ∈ s, (a i)^3 := by
  have h1 : (∑ i ∈ s, Real.sqrt (a i) * (a i * Real.sqrt (a i))) =
      ∑ i ∈ s, (a i)^2 := by
    apply sum_congr rfl
    intro i hi
    calc
      _ = a i * (Real.sqrt (a i))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (ha i hi),sq]
  have h2 : (∑ i ∈ s, (Real.sqrt (a i))^2) = ∑ i ∈ s, a i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (ha i hi)
  have h3 : (∑ i ∈ s, (a i * Real.sqrt (a i))^2) = ∑ i ∈ s, (a i)^3 := by
    apply sum_congr rfl
    intro i hi
    rw [mul_pow,Real.sq_sqrt (ha i hi)]
    ring
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (a i))
    (fun i => a i * Real.sqrt (a i))
  rwa [h1,h2,h3] at h

theorem positive_part (e : Fin n → ℝ) (hT : 0 < T)
    (ht : ∀ i, e i ≤ T) (hcard : (univ.filter fun i => 1 < e i).card ≤ 1)
    (j : ℕ) (hj : 1 ≤ j) :
    (∑ i ∈ univ.filter (fun i => ¬ e i < 0), (e i)^j) ≤
      T^j + ∑ i ∈ univ.filter (fun i => ¬ e i < 0), e i := by
  let s := univ.filter fun i => ¬ e i < 0
  let t := univ.filter fun i => 1 < e i
  let a := fun i => if 1 < e i then T^j else (0:ℝ)
  have hs : (∑ i ∈ s, a i) ≤ T^j := by
    have hall : (∑ i ∈ univ, a i) = (t.card:ℝ)*T^j := by
      unfold a t
      rw [← sum_filter,sum_const,nsmul_eq_mul]
    have ha : ∀ i, 0 ≤ a i := by intro i; unfold a; split <;> positivity
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => ha i)).trans ?_
    rw [hall]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hcard)
  calc
    _ ≤ ∑ i ∈ s, (a i + e i) := by
      refine sum_le_sum fun i hi => ?_
      have hp := not_lt.mp (mem_filter.mp hi).2
      unfold a
      split
      · exact (pow_le_pow_left₀ hp (ht i) _).trans (le_add_of_nonneg_right hp)
      · rename_i h
        rw [zero_add]
        exact pow_le_of_le_one hp (not_lt.mp h) (by omega)
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add_left hs _

end Contact.Moments
