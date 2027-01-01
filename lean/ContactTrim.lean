import ContactSparse

/-!
# Trimming rows of the excess distance matrix
-/

noncomputable section
namespace Contact.Sparse
open Finset
open scoped Classical
variable {n d N : ℕ} {t : ℝ}

theorem row_total (A : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i, ((row A i).card:ℝ)) = (supportPairs A).card := by
  unfold supportPairs
  rw [← sum_boole,Fintype.sum_prod_type'
    (fun i j => if A i j ≠ 0 then (1:ℝ) else 0)]
  simp only [sum_boole,row]

theorem trim_rows (A : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n)
    (ht : 0 < t) (hm : ((supportPairs A).card:ℝ) ≤ t^2*n^2) :
    ∃ s : Finset (Fin n), (1-t)*n ≤ (s.card:ℝ) ∧
      ∀ i ∈ s, ((row A i).card:ℝ) ≤ t*n := by
  let P := fun i => ((row A i).card:ℝ) ≤ t*n
  let bad := univ.filter fun i => ¬ P i
  let good := univ.filter P
  have hsum : (bad.card:ℝ)*(t*n) ≤ ((supportPairs A).card:ℝ) := by
    rw [← row_total,← nsmul_eq_mul,← sum_const]
    apply (sum_le_sum (s := bad) (g := fun i => ((row A i).card:ℝ))
      (fun i hi => le_of_not_ge (mem_filter.mp hi).2)).trans
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  have ht' : (bad.card:ℝ) ≤ t*n := by
    apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < t*(n:ℝ))).mp
    linarith only [hsum,hm]
  have hcard : good.card + bad.card = n :=
    (card_filter_add_card_filter_not (s := univ) P).trans
      (card_univ.trans (Fintype.card_fin n))
  have hc : (good.card:ℝ) + bad.card = (n:ℝ) := by exact_mod_cast hcard
  exact ⟨good,by linarith,fun i hi => (mem_filter.mp hi).2⟩

theorem gap_pull (p : Fin n → Pt d) {f : Fin N → Fin n} (hf : Function.Injective f)
    (i j : Fin N) : gapMatrix (p ∘ f) i j = gapMatrix p (f i) (f j) := by
  simp [gapMatrix,hf.eq_iff]

theorem trimmed (p : Fin n → Pt d) (hn : 0 < n) (ha : ∀ i j, 0 ≤ gapMatrix p i j)
    (ht : 0 < t) (ht' : t ≤ 1/2)
    (hm : ((supportPairs (gapMatrix p)).card:ℝ) ≤ t^2*n^2) :
    ∃ N : ℕ, ∃ q : Fin N → Pt d, 0 < N ∧ (1-t)*n ≤ (N:ℝ) ∧ N ≤ n ∧
      (∀ i j, 0 ≤ gapMatrix q i j) ∧
      (∀ i, ((row (gapMatrix q) i).card:ℝ) ≤ 2*t*N) ∧
      (supportPairs (gapMatrix q)).card ≤ (supportPairs (gapMatrix p)).card := by
  obtain ⟨s,hs,hs'⟩ := trim_rows (gapMatrix p) hn ht hm
  let f : Fin s.card → Fin n := fun i => (s.equivFin.symm i).val
  have hf : Function.Injective f := Subtype.val_injective.comp s.equivFin.symm.injective
  have hn' : 0 < (n:ℝ) := by positivity
  have h2 : (n:ℝ) ≤ 2*s.card := by linarith [mul_le_mul_of_nonneg_right ht' hn'.le]
  have hs0 : 0 < (s.card:ℝ) := by linarith
  have hsmall : s.card ≤ n := (card_le_univ s).trans_eq (Fintype.card_fin n)
  refine ⟨s.card,p ∘ f,by exact_mod_cast hs0,hs,hsmall,?_,?_,?_⟩
  · intro i j
    rw [gap_pull p hf]
    exact ha _ _
  · intro i
    have hc : (row (gapMatrix (p ∘ f)) i).card ≤ (row (gapMatrix p) (f i)).card := by
      refine card_le_card_of_injOn f ?_ hf.injOn
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _,by
        rw [← gap_pull p hf]
        exact (mem_filter.mp hj).2⟩
    have hcr : ((row (gapMatrix (p ∘ f)) i).card:ℝ) ≤
        (row (gapMatrix p) (f i)).card := by exact_mod_cast hc
    linarith only [hcr,hs' (f i) (s.equivFin.symm i).property,mul_le_mul_of_nonneg_left h2 ht.le]
  · refine card_le_card_of_injOn (Prod.map f f) ?_ (hf.prodMap hf).injOn
    intro u hu
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change gapMatrix p (f u.1) (f u.2) ≠ 0
    rw [← gap_pull p hf]
    exact (mem_filter.mp hu).2

end Contact.Sparse
