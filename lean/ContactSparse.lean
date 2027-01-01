import ContactGaps

/-!
# Two inequalities for a sparse nonnegative array
-/

noncomputable section
namespace Contact.Sparse
open Finset
open scoped Classical
variable {ι : Type*} {n d : ℕ}

theorem mixed (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i) * (∑ i ∈ s, a i ^ 2) ≤ (s.card:ℝ) * ∑ i ∈ s, a i ^ 3 := by
  have h (i : ι) (hi : i ∈ s) :
      3 * a i * (∑ j ∈ s, a j ^ 2) ≤ s.card * a i ^ 3 + 2 * ∑ j ∈ s, a j ^ 3 := by
    have hc := sum_le_sum (s := s) (f := fun j => 3 * a i * a j ^ 2)
      (g := fun j => a i ^ 3 + 2 * a j ^ 3) fun j hj => by
        linarith only [mul_nonneg (show 0 ≤ a i + 2*a j by linarith [ha i hi,ha j hj])
          (sq_nonneg (a i-a j))]
    simpa only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] using hc
  have hh := sum_le_sum h
  simp only [sum_add_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul] at hh
  linarith

theorem moment_support (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i ^ 2)^3 ≤ (s.card:ℝ) * (∑ i ∈ s, a i ^ 3)^2 := by
  have hs : 0 ≤ ∑ i ∈ s, a i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have ht : 0 ≤ ∑ i ∈ s, a i ^ 3 := sum_nonneg fun i hi => pow_nonneg (ha i hi) _
  calc
    _ = (∑ i ∈ s, a i ^ 2)^2 * (∑ i ∈ s, a i ^ 2) := by ring
    _ ≤ ((∑ i ∈ s, a i) * (∑ i ∈ s, a i ^ 3)) * (∑ i ∈ s, a i ^ 2) :=
      mul_le_mul_of_nonneg_right (Moments.moments s a ha) hs
    _ = ((∑ i ∈ s, a i) * (∑ i ∈ s, a i ^ 2)) * (∑ i ∈ s, a i ^ 3) := by ring
    _ ≤ (s.card * (∑ i ∈ s, a i ^ 3)) * (∑ i ∈ s, a i ^ 3) :=
      mul_le_mul_of_nonneg_right (mixed s a ha) ht
    _ = _ := by ring

def row (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :=
  univ.filter fun j => A i j ≠ 0

def mean (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) := (∑ j, A i j) / (n:ℝ)

theorem unfilter (s : Finset ι) (a : ι → ℝ) (f : ℝ → ℝ) (h : f 0 = 0) :
    (∑ i ∈ s.filter (fun i => a i ≠ 0), f (a i)) = ∑ i ∈ s, f (a i) := by
  apply sum_subset (filter_subset _ _)
  intro i hi hout
  have hz : a i = 0 := by_contra fun hne => hout (mem_filter.mpr ⟨hi,hne⟩)
  rw [hz,h]

theorem support_cubed (A : Matrix (Fin n) (Fin n) ℝ) (ha : ∀ i j, 0 ≤ A i j) :
    (∑ i, ∑ j, (A i j)^2)^3 ≤ (supportPairs A).card * (∑ i, ∑ j, (A i j)^3)^2 := by
  have he (k : ℕ) (hk : k ≠ 0) :
      (∑ p ∈ supportPairs A, (A p.1 p.2)^k) = ∑ i, ∑ j, (A i j)^k :=
    (unfilter univ (fun p : Fin n × Fin n => A p.1 p.2) (fun t => t^k)
      (zero_pow hk)).trans (Fintype.sum_prod_type' (fun i j => (A i j)^k))
  have hu := moment_support (supportPairs A) (fun p => A p.1 p.2) (fun p _ => ha p.1 p.2)
  rwa [he 2 (by decide),he 3 (by decide)] at hu

end Contact.Sparse
