import ContactTrace
import ContactThreshold

/-!
# A support bound from inertia and capped scaling
-/

noncomputable section
namespace Contact
open Finset
open scoped Classical
variable {n k r : ℕ} {T z : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}

/-- The spectral conclusions needed for every scaled copy. -/
def SpectralData (A : Matrix (Fin n) (Fin n) ℝ) (k r : ℕ) : Prop :=
  ∀ (w : Fin n → ℝ), (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
    k ≤ (univ.filter fun i => w i = 1).card →
    ∀ (B : Matrix (Fin n) (Fin n) ℝ), (∀ i j, B i j = w i * A i j * w j) →
    (∀ i j, 0 ≤ B i j) → ∀ (T : ℝ), (∀ i, (∑ j, B i j) ≤ T) →
    ∃ e : Fin n → ℝ, (∑ i, e i) = 0 ∧
      (∑ i, e i ^ 2) = (∑ i, ∑ j, (B i j)^2) ∧ (0 ≤ ∑ i, e i ^ 3) ∧
      (∀ i, e i ≤ T) ∧ (univ.filter fun i => e i < 0).card ≤ r ∧
      (univ.filter fun i => 1 < e i).card ≤ 1 ∧
      k ≤ (univ.filter fun i => 1 ≤ e i).card + r

def scaleMatrix (A : Matrix (Fin n) (Fin n) ℝ) (x : Balance.Box n) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (x i : ℝ) * A i j * (x j : ℝ)

theorem scale_rows (A : Matrix (Fin n) (Fin n) ℝ) (x : Balance.Box n) (i : Fin n) :
    (∑ j, scaleMatrix A x i j) = Balance.row A x i := by
  simp only [scaleMatrix,Matrix.of_apply,Balance.row,Balance.mass,mul_sum,mul_assoc]

theorem scale_nonneg (ha : ∀ i j, 0 ≤ A i j) (x : Balance.Box n) (i j : Fin n) :
    0 ≤ scaleMatrix A x i j :=
  mul_nonneg (mul_nonneg (Balance.lo x i) (ha i j)) (Balance.lo x j)

theorem small_cap (ha : ∀ i j, 0 ≤ A i j) (hs : SpectralData A k r) (hk : r < k)
    (x : Balance.Box n) (h : ∀ i, Balance.row A x i < 1) :
    (Balance.full x).card < k := by
  by_contra! hc
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by
    have hu := card_le_univ (Balance.full x)
    rw [Fintype.card_fin] at hu
    omega)
  obtain ⟨i,_,hi⟩ := exists_max_image univ (Balance.row A x) univ_nonempty
  obtain ⟨e,_,_,_,he,_,_,ht⟩ := hs (fun i => (x i : ℝ)) (fun i => (x i).property) hc
    (scaleMatrix A x) (fun _ _ => rfl) (scale_nonneg ha x) (Balance.row A x i)
    (fun j => by rw [scale_rows]; exact hi j (mem_univ j))
  have he' : (univ.filter fun j => 1 ≤ e j) = ∅ := by
    ext j
    simp [(he j).trans_lt (h i) |>.not_ge]
  rw [he',card_empty] at ht
  omega

def supportPairs (A : Matrix (Fin n) (Fin n) ℝ) : Finset (Fin n × Fin n) :=
  univ.filter fun p => A p.1 p.2 ≠ 0

theorem on_support (A : Matrix (Fin n) (Fin n) ℝ) (x : Balance.Box n)
    (g : ℝ → ℝ) (hg : g 0 = 0) :
    (∑ p ∈ supportPairs A, g (scaleMatrix A x p.1 p.2)) =
    ∑ i, ∑ j, g (scaleMatrix A x i j) := by
  rw [← Fintype.sum_prod_type' (fun i j => g (scaleMatrix A x i j))]
  apply sum_subset (subset_univ _)
  intro p hp hx
  have he : A p.1 p.2 = 0 := by
    by_contra hn
    exact hx (mem_filter.mpr ⟨hp,hn⟩)
  simp [scaleMatrix,he,hg]

theorem support_cauchy (A : Matrix (Fin n) (Fin n) ℝ) (x : Balance.Box n) :
    (∑ i, Balance.row A x i)^2 ≤ (supportPairs A).card *
      (∑ i, ∑ j, (scaleMatrix A x i j)^2) := by
  have h := Moments.sum_sq (supportPairs A) (fun p => scaleMatrix A x p.1 p.2)
  have h1 := on_support A x (fun t => t) rfl
  have h2 := on_support A x (fun t => t^2) (by norm_num)
  simp only [scale_rows] at h1
  rwa [h1,h2] at h

theorem near_support (ha : ∀ i j, 0 ≤ A i j) (hsym : ∀ i j, A i j = A j i)
    (hs : SpectralData A k r) (hr : 0 < r) (hk : 2*r < k) (hkn : k ≤ n)
    (hz : 0 ≤ z) (hc : (r:ℝ)*k*(k-r) ≤ z^3 * (k-2*(r:ℝ))^2)
    {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    (((n:ℝ)-k+1)*b^2)^2 ≤ (supportPairs A).card * (1+z) := by
  obtain ⟨T,x,hT,hx,hcap,hlow⟩ := Balance.balance ha hsym hkn hb hb1
    (small_cap ha hs (by omega))
  obtain ⟨e,h0,h2,h3,ht,hn,hp,hu⟩ := hs (fun i => (x i : ℝ)) (fun i => (x i).property)
    hx (scaleMatrix A x) (fun _ _ => rfl) (scale_nonneg ha x) T
    (fun i => by rw [scale_rows]; exact hcap i)
  have hupp := Moments.spectrum_bound e hr hk hT hz hc h0 h3 ht hn hp hu
  rw [h2] at hupp
  have hnk : 0 < (n:ℝ)-k+1 := by
    have h : (k:ℝ) ≤ n := by exact_mod_cast hkn
    linarith
  apply (mul_le_mul_iff_of_pos_right (pow_pos hT 2)).mp
  rw [← mul_pow, mul_assoc ((supportPairs A).card:ℝ)]
  exact (pow_le_pow_left₀ (by positivity) hlow 2).trans ((support_cauchy A x).trans
    (mul_le_mul_of_nonneg_left hupp (Nat.cast_nonneg _)))

end Contact
