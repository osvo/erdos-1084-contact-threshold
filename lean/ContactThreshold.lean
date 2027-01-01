import ContactBalance

/-!
# Selecting a scale with many large rows and many unscaled coordinates

Two consecutive terms of a geometric progression replace a continuous
threshold. The resulting arbitrarily small slack is removed in the final bound.
-/

noncomputable section
namespace Contact.Balance
open Finset
open scoped Classical
variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
variable {b : ℝ}

theorem large_scale (ha : ∀ i j, 0 ≤ A i j) (hs : ∀ i j, A i j = A j i)
    (hb1 : b < 1) {T : ℝ} (hT : 0 < T)
    (hlarge : (∑ i, ∑ j, A i j) ≤ b*T) :
    (full (weights ha (1-b) hT)).card = n := by
  let x := weights ha (1-b) hT
  have hx : step A (1-b) T x = x := fixed ha hs (by linarith) hT
  have hbnd (i : Fin n) : mass A x i ≤ b*T := by
    calc
      _ ≤ ∑ j, A i j := sum_le_sum fun j _ =>
        mul_le_of_le_one_right (ha i j) (hi x j)
      _ ≤ ∑ l, ∑ j, A l j := single_le_sum (f := fun l => ∑ j, A l j)
        (fun l _ => sum_nonneg fun j _ => ha l j) (mem_univ i)
      _ ≤ _ := hlarge
  have he : full x = univ := by
    ext i
    simp only [full,mem_univ,mem_filter,true_and,iff_true]
    have hi' := (div_le_iff₀ hT).mpr (hbnd i)
    rw [← hx]
    change 1 / max 1 (1-b + mass A x i / T) = 1
    rw [max_eq_left (by linarith),div_one]
  change (full x).card = n
  rw [he,card_univ,Fintype.card_fin]

theorem crossing (ha : ∀ i j, 0 ≤ A i j) (hs : ∀ i j, A i j = A j i)
    (hk : k ≤ n) (hb : 0 < b) (hb1 : b < 1)
    (hsmall : ∀ x : Box n, (∀ i, row A x i < 1) → (full x).card < k) :
    ∃ (T : ℝ) (hT : 0 < T) (hS : 0 < b*T),
      k ≤ (full (weights ha (1-b) hT)).card ∧
      (full (weights ha (1-b) hS)).card < k := by
  let t : ℕ → ℝ := fun j => (1/b)^j / 2
  have hp (j : ℕ) : 0 < t j := by unfold t; positivity
  let good : ℕ → Prop := fun j => k ≤ (full (weights ha (1-b) (hp j))).card
  have hg : ∃ j, good j := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (2*(∑ i, ∑ l, A i l)/b)
      ((lt_div_iff₀ hb).mpr (by linarith : (1:ℝ)*b < 1))
    have hbig : (∑ i, ∑ l, A i l) ≤ b*t j := by
      unfold t
      linarith [(div_lt_iff₀ hb).mp hj]
    exact ⟨j, hk.trans_eq (large_scale ha hs hb1 (hp j) hbig).symm⟩
  have hnz : ¬ good 0 := by
    apply not_le.mpr
    apply hsmall
    intro i
    have h := (row_bounds ha hs (show 0 < 1-b by linarith) (hp 0) i).1
    exact h.trans_lt (by norm_num [t])
  have hj := Nat.find_spec hg
  have hl := fun j (h : j < Nat.find hg) => Nat.find_min hg h
  cases he : Nat.find hg with
  | zero => rw [he] at hj; contradiction
  | succ j =>
    rw [he] at hj
    have hj' := hl j (by omega)
    have heq : b * t (j+1) = t j := by
      dsimp [t]
      rw [pow_succ]
      field_simp
    refine ⟨t (j+1),hp _,mul_pos hb (hp _),hj,?_⟩
    have htransport : ∀ (a c : ℝ) (hp' : 0 < a) (hc' : 0 < c), a = c →
        weights ha (1-b) hp' = weights ha (1-b) hc' := by
      rintro a _ hp' hc' rfl
      rfl
    rw [htransport _ _ (mul_pos hb (hp (j+1))) (hp j) heq]
    exact not_le.mp hj'

theorem balance (ha : ∀ i j, 0 ≤ A i j) (hs : ∀ i j, A i j = A j i)
    (hk : k ≤ n) (hb : 0 < b) (hb1 : b < 1)
    (hsmall : ∀ x : Box n, (∀ i, row A x i < 1) → (full x).card < k) :
    ∃ (T : ℝ) (x : Box n), 0 < T ∧ k ≤ (full x).card ∧
      (∀ i, row A x i ≤ T) ∧ ((n:ℝ)-k+1)*b^2*T ≤ ∑ i, row A x i := by
  obtain ⟨T,hT,hS,hx,hy⟩ := crossing ha hs hk hb hb1 hsmall
  let x := weights ha (1-b) hT
  let y := weights ha (1-b) hS
  have hη : 0 < 1-b := by linarith
  have hxy : y ≤ x := weights_mono ha hs hη hS hT (mul_le_of_le_one_left hT.le hb1.le)
  refine ⟨T,x,hT,hx,fun i => (row_bounds ha hs hη hT i).1,?_⟩
  let g := univ.filter fun i => ¬ (y i : ℝ) = 1
  have hc : n + 1 ≤ g.card + k := by
    have he : (full y).card + g.card = n := by
      unfold full g
      rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
    change (full y).card < k at hy
    omega
  have hg : (n:ℝ)-k+1 ≤ g.card := by
    have hc' : (n:ℝ) + 1 ≤ (g.card:ℝ) + k := by exact_mod_cast hc
    linarith
  calc
    _ ≤ (g.card:ℝ) * (b^2*T) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hg (by positivity)
    _ = ∑ _i ∈ g, b^2*T := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ g, row A x i := by
      apply sum_le_sum
      intro i hi'
      have hyi : (y i : ℝ) < 1 := lt_of_le_of_ne (hi y i) (mem_filter.mp hi').2
      rw [show b^2*T = (1-(1-b))*(b*T) by ring]
      exact ((row_bounds ha hs hη hS i).2 hyi).trans (row_mono ha hxy i)
    _ ≤ ∑ i, row A x i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => mul_nonneg (lo x i) (mass_nonneg ha x i))

end Contact.Balance
