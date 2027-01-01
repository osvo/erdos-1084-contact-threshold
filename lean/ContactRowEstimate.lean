import ContactSparse

/-!
# Row averages after deleting high-degree vertices in the complement
-/

noncomputable section
namespace Contact.Sparse
open Finset
open scoped Classical
variable {n d : ℕ} {θ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}

theorem mean_nonneg (ha : ∀ i j, 0 ≤ A i j) (i : Fin n) :
    0 ≤ mean A i := div_nonneg (sum_nonneg fun j _ => ha i j) (by positivity)

theorem gap_small (p : Fin n → Pt d) (hn : 0 < n)
    (ht : 2*θ < 1) (hr : ∀ i, ((row (gapMatrix p) i).card:ℝ) ≤ θ*n) (i j : Fin n) :
    gapMatrix p i j ≤ 3 := by
  have hn' : 0 < (n:ℝ) := by positivity
  obtain ⟨l,hl⟩ : ∃ l, l ∉ row (gapMatrix p) i ∪ row (gapMatrix p) j := by
    by_contra! h
    have hu : univ ⊆ row (gapMatrix p) i ∪ row (gapMatrix p) j := fun x _ => h x
    have hc := (card_le_card hu).trans (card_union_le _ _)
    rw [card_univ,Fintype.card_fin] at hc
    have hh : (n:ℝ) ≤ (row (gapMatrix p) i).card + ((row (gapMatrix p) j).card:ℝ) :=
      by exact_mod_cast hc
    linarith only [hh,hr i,hr j,mul_lt_mul_of_pos_right ht hn']
  have hh (k : Fin n) (hk : l ∉ row (gapMatrix p) k) : dist (p k) (p l) ≤ 1 := by
    by_cases he : k = l
    · simp [he]
    have hz : gapMatrix p k l = 0 :=
      by_contra fun hne => hk (mem_filter.mpr ⟨mem_univ _,hne⟩)
    simp only [gapMatrix,Matrix.of_apply,if_neg he] at hz
    nlinarith
  rw [mem_union,not_or] at hl
  have h : dist (p i) (p j) ≤ 2 := by
    linarith [dist_triangle_right (p i) (p j) (p l),hh i hl.1,hh j hl.2]
  simp only [gapMatrix,Matrix.of_apply]
  split
  · norm_num
  nlinarith [dist_nonneg (x := p i) (y := p j)]

theorem row_estimate (ha : ∀ i j, 0 ≤ A i j) (hu : ∀ i j, A i j ≤ 3)
    (hn : 0 < n) (ht : 0 ≤ θ) (i : Fin n) (hr : ((row A i).card:ℝ) ≤ θ*n) :
    mean A i ≤ 3*θ ∧
    mean A i * (∑ j, A i j ^ 2) ≤ θ * (∑ j, A i j ^ 3) ∧
    n * mean A i ^ 3 ≤ θ^2 * (∑ j, A i j ^ 3) := by
  have hp : 0 < (n:ℝ) := by positivity
  have h1 : (∑ j ∈ row A i, A i j) = ∑ j, A i j :=
    unfilter univ (A i) (fun t => t) rfl
  have h2 : (∑ j ∈ row A i, (A i j)^2) = ∑ j, (A i j)^2 :=
    unfilter univ (A i) (fun t => t^2) (by norm_num)
  have h3 : (∑ j ∈ row A i, (A i j)^3) = ∑ j, (A i j)^3 :=
    unfilter univ (A i) (fun t => t^3) (by norm_num)
  have hs := Moments.sum_sq (row A i) (A i)
  have hm := mixed (row A i) (A i) (fun j _ => ha i j)
  rw [h1,h2] at hs
  rw [h1,h2,h3] at hm
  have hps : 0 ≤ ∑ j, A i j := sum_nonneg fun j _ => ha i j
  have hpc : 0 ≤ ∑ j, A i j ^ 3 := sum_nonneg fun j _ => pow_nonneg (ha i j) _
  have hpp := hm.trans (mul_le_mul_of_nonneg_right hr hpc)
  unfold mean
  refine ⟨?_,?_,?_⟩
  · apply (div_le_iff₀ hp).mpr
    have h := sum_le_sum (s := row A i) (fun j _ => hu i j)
    rw [h1,sum_const,nsmul_eq_mul] at h
    linarith
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hp).mpr
    linarith only [hpp]
  · have he : (∑ j, A i j)^3 ≤ (θ*n)^2 * ∑ j, A i j ^ 3 := by
      calc
        _ = (∑ j, A i j)^2 * ∑ j, A i j := by ring
        _ ≤ ((row A i).card * (∑ j, A i j ^ 2)) * (∑ j, A i j) :=
          mul_le_mul_of_nonneg_right hs hps
        _ = (row A i).card * ((∑ j, A i j) * ∑ j, A i j ^ 2) := by ring
        _ ≤ (θ*n) * ((θ*n) * ∑ j, A i j ^ 3) :=
          mul_le_mul hr hpp (mul_nonneg hps (sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
        _ = _ := by ring
    rw [div_pow,← mul_div_assoc]
    apply (div_le_iff₀ (pow_pos hp 3)).mpr
    linarith only [mul_le_mul_of_nonneg_left he hp.le]

end Contact.Sparse
