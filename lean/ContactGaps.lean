import ContactSupport
import ContactPairs

/-!
# Noncontacts as the support of a matrix
-/

noncomputable section
namespace Contact
open Finset Filter Topology
open scoped Classical
variable {n k r d : ℕ} {z : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}

theorem matrix_support (ha : ∀ i j, 0 ≤ A i j) (hsym : ∀ i j, A i j = A j i)
    (hs : SpectralData A k r) (hr : 0 < r) (hk : 2*r < k) (hkn : k ≤ n)
    (hz : 0 ≤ z) (hc : (r:ℝ)*k*(k-r) ≤ z^3 * (k-2*(r:ℝ))^2) :
    ((n:ℝ)-k+1)^2 ≤ (supportPairs A).card * (1+z) := by
  let g : ℝ → ℝ := fun b => (((n:ℝ)-k+1)*b^2)^2
  have h : Continuous g := by unfold g; fun_prop
  have ht : Tendsto g (𝓝[<] (1:ℝ)) (𝓝 (g 1)) := h.continuousWithinAt
  have h' : g 1 ≤ (supportPairs A).card * (1+z) := by
    apply le_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with b hb
    exact near_support ha hsym hs hr hk hkn hz hc hb.1 hb.2
  simpa [g] using h'

def gapMatrix (p : Fin n → Pt d) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then 0 else dist (p i) (p j) ^ 2 - 1

theorem gap_symm (p : Fin n → Pt d) (i j : Fin n) :
    gapMatrix p i j = gapMatrix p j i := by
  simp only [gapMatrix,Matrix.of_apply]
  by_cases h : i = j
  · subst j; rfl
  rw [if_neg h,if_neg (Ne.symm h),dist_comm]

theorem gap_nonneg {s : Finset (Pt d)} (hs : Sep s) (e : Fin n ≃ s) (i j : Fin n) :
    0 ≤ gapMatrix (fun l => (e l : Pt d)) i j := by
  simp only [gapMatrix,Matrix.of_apply]
  split
  · exact le_rfl
  rename_i hne
  have h : (e i : Pt d) ≠ e j := fun h => hne (e.injective (Subtype.ext h))
  have hu := hs (e i) (e i).2 (e j) (e j).2 h
  nlinarith

theorem point_indicator (p : Fin n → Pt d) (i j : Fin n) :
    (if gapMatrix p i j ≠ 0 then (1:ℝ) else 0) =
    1 - (if i = j then (1:ℝ) else 0) - bond (p i) (p j) := by
  by_cases h : i = j
  · simp [h,gapMatrix]
  by_cases ht : dist (p i) (p j) = 1
  · simp [gapMatrix,h,bond,ht]
  have hg : dist (p i) (p j)^2 - 1 ≠ 0 := by
    intro he
    apply ht
    nlinarith [dist_nonneg (x := p i) (y := p j)]
  simp [gapMatrix,h,hg,bond,ht]

theorem bond_sum {s : Finset (Pt d)} (e : Fin n ≃ s) :
    (∑ i, ∑ j, bond (e i : Pt d) (e j : Pt d)) = 2 * contacts s := by
  have h (x : Pt d) : (∑ j, bond x (e j : Pt d)) = degree s x :=
    (e.sum_comp (fun y => bond x (y : Pt d))).trans (sum_coe_sort s (bond x))
  simp only [h]
  have h' := (e.sum_comp (fun y => degree s (y : Pt d))).trans (sum_coe_sort s (degree s))
  rw [h',contacts]
  ring

theorem gap_count {s : Finset (Pt d)} (e : Fin n ≃ s) :
    ((supportPairs (gapMatrix (fun l => (e l : Pt d)))).card : ℝ) =
    2 * ((n.choose 2 : ℝ) - contacts s) := by
  let p : Fin n → Pt d := fun i => (e i : Pt d)
  have hd : (∑ i, ∑ j : Fin n, if i = j then (1:ℝ) else 0) = n := by simp
  have ht : (∑ i, ∑ j, bond (p i) (p j)) = 2 * contacts s := bond_sum e
  change ((supportPairs (gapMatrix p)).card : ℝ) = _
  unfold supportPairs
  rw [← sum_boole, Fintype.sum_prod_type'
    (fun i j => if gapMatrix p i j ≠ 0 then (1:ℝ) else 0)]
  simp only [point_indicator,sum_sub_distrib]
  rw [hd,ht,Nat.cast_choose_two]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Contact
