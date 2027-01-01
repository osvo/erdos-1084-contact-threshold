import ContactBasic
import Mathlib.Order.FixedPoints
import Mathlib.Tactic

/-!
# Symmetric scaling with a cap on each weight

An order-theoretic proof. The greatest fixed point of the second iterate
is already a fixed point of the order-reversing map by symmetry.
-/

noncomputable section
namespace Contact.Balance
open Finset
open scoped Classical
variable {n : ℕ}

abbrev Box (n : ℕ) := Fin n → Set.Icc (0:ℝ) 1

def mass (A : Matrix (Fin n) (Fin n) ℝ) (x : Box n) (i : Fin n) : ℝ :=
  ∑ j, A i j * (x j : ℝ)

def row (A : Matrix (Fin n) (Fin n) ℝ) (x : Box n) (i : Fin n) : ℝ :=
  (x i : ℝ) * mass A x i

def full (x : Box n) := univ.filter fun i => (x i : ℝ) = 1

variable {A : Matrix (Fin n) (Fin n) ℝ}
variable {η T S : ℝ}

theorem lo (x : Box n) (i : Fin n) : 0 ≤ (x i : ℝ) := (x i).property.1
theorem hi (x : Box n) (i : Fin n) : (x i : ℝ) ≤ 1 := (x i).property.2

theorem mass_nonneg (ha : ∀ i j, 0 ≤ A i j) (x : Box n) (i : Fin n) :
    0 ≤ mass A x i :=
  sum_nonneg fun j _ => mul_nonneg (ha i j) (lo x j)

theorem mass_mono (ha : ∀ i j, 0 ≤ A i j) {x y : Box n} (h : x ≤ y) (i : Fin n) :
    mass A x i ≤ mass A y i :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (ha i j)

theorem row_mono (ha : ∀ i j, 0 ≤ A i j) {x y : Box n} (h : x ≤ y) (i : Fin n) :
    row A x i ≤ row A y i :=
  mul_le_mul (h i) (mass_mono ha h i) (mass_nonneg ha x i) (lo y i)

theorem mixed (hs : ∀ i j, A i j = A j i) (x y : Box n) :
    (∑ i, (x i : ℝ) * mass A y i) = ∑ i, (y i : ℝ) * mass A x i := by
  simp only [mass,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hs j i]
  ring

def step (A : Matrix (Fin n) (Fin n) ℝ) (η T : ℝ) (x : Box n) : Box n :=
  fun i => ⟨1 / max 1 (η + mass A x i / T), by
    have h : 1 ≤ max 1 (η + mass A x i / T) := le_max_left _ _
    exact ⟨div_nonneg zero_le_one (zero_le_one.trans h),div_le_one_of_le₀ h (zero_le_one.trans h)⟩⟩

theorem step_pos (A : Matrix (Fin n) (Fin n) ℝ) (η T : ℝ) (x : Box n) (i : Fin n) :
    0 < (step A η T x i : ℝ) :=
  div_pos zero_lt_one (lt_max_of_lt_left zero_lt_one)

theorem anti (ha : ∀ i j, 0 ≤ A i j) (η : ℝ) (hT : 0 < T) : Antitone (step A η T) := by
  intro x y h i
  exact one_div_le_one_div_of_le (lt_max_of_lt_left zero_lt_one)
    (max_le_max le_rfl (add_le_add_right (div_le_div_of_nonneg_right (mass_mono ha h i) hT.le) _))

def twice (ha : ∀ i j, 0 ≤ A i j) (η : ℝ) (hT : 0 < T) : Box n →o Box n :=
  ⟨step A η T ∘ step A η T, (anti ha η hT).comp (anti ha η hT)⟩

def weights (ha : ∀ i j, 0 ≤ A i j) (η : ℝ) (hT : 0 < T) : Box n :=
  OrderHom.gfp (twice ha η hT)

theorem update (A : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (hT : 0 < T)
    (x : Box n) (i : Fin n) :
    (step A η T x i : ℝ) * (η*T + mass A x i) = min T (η*T + mass A x i) := by
  change 1 / max 1 (η + mass A x i / T) * _ = _
  rcases le_total (η + mass A x i / T) 1 with h|h
  · have h' := (div_le_iff₀ hT).mp (show mass A x i / T ≤ 1 - η by linarith)
    rw [max_eq_left h,min_eq_right (by linarith),div_one,one_mul]
  have h' := (le_div_iff₀ hT).mp (show 1 - η ≤ mass A x i / T by linarith)
  rw [max_eq_right h,min_eq_left (by linarith),div_mul_eq_mul_div,one_mul]
  exact (div_eq_iff (by linarith : η + mass A x i / T ≠ 0)).mpr (by field_simp)

theorem fixed (ha : ∀ i j, 0 ≤ A i j) (hs : ∀ i j, A i j = A j i)
    (hη : 0 < η) (hT : 0 < T) :
    step A η T (weights ha η hT) = weights ha η hT := by
  let x := weights ha η hT
  let y := step A η T x
  have hy : step A η T y = x := OrderHom.map_gfp (twice ha η hT)
  have hxy : y ≤ x := by
    apply (twice ha η hT).le_gfp
    change y ≤ step A η T (step A η T y)
    rw [hy]
  have he (i : Fin n) :
      (x i : ℝ) * (η*T + mass A y i) ≤ (y i : ℝ) * (η*T + mass A x i) := by
    have h := update A η hT y i
    rw [hy] at h
    change _ ≤ (step A η T x i : ℝ) * _
    rw [h, update A η hT x i]
    exact min_le_min le_rfl (add_le_add_right (mass_mono ha hxy i) _)
  have hsum := sum_le_sum (s := univ) (fun i _ => he i)
  simp only [mul_add, sum_add_distrib, ← sum_mul, mixed hs x y] at hsum
  have hle := (mul_le_mul_iff_of_pos_right (mul_pos hη hT)).mp (le_of_add_le_add_right hsum)
  have hpoint : ∀ i ∈ (univ : Finset (Fin n)), (y i : ℝ) ≤ (x i : ℝ) := fun i _ => hxy i
  have htot := le_antisymm (sum_le_sum hpoint) hle
  exact funext fun i => Subtype.ext ((sum_eq_sum_iff_of_le hpoint).mp htot i (mem_univ _))

theorem unit_upper (A : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (hT : 0 < T) (hS : T ≤ S)
    (hη : 0 ≤ η) (x : Box n) (i : Fin n) :
    (step A η S x i : ℝ) * T ≤ (step A η T x i : ℝ) * S := by
  have hS' := hT.trans_le hS
  change 1 / max 1 (η + mass A x i / S) * T ≤ 1 / max 1 (η + mass A x i / T) * S
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul,one_mul,
    div_le_div_iff₀ (lt_max_of_lt_left zero_lt_one) (lt_max_of_lt_left zero_lt_one)]
  rw [mul_max_of_nonneg _ _ hT.le, mul_max_of_nonneg _ _ hS'.le, mul_one, mul_one,
    mul_add, mul_add, mul_div_cancel₀ _ hT.ne', mul_div_cancel₀ _ hS'.ne']
  exact max_le_max hS (by gcongr)

theorem weights_mono (ha : ∀ i j, 0 ≤ A i j) (hs : ∀ i j, A i j = A j i)
    (hη : 0 < η) (hT : 0 < T) (hS : 0 < S) (hle : T ≤ S) :
    weights ha η hT ≤ weights ha η hS := by
  let x := weights ha η hT
  have hx : step A η T x = x := fixed ha hs hη hT
  have hf (i : Fin n) : (step A η S x i : ℝ) * T ≤ (x i : ℝ) * S := by
    have h := unit_upper A η hT hle hη.le x i
    rwa [hx] at h
  have hh (i : Fin n) : mass A (step A η S x) i / S ≤ mass A x i / T := by
    rw [div_le_div_iff₀ hS hT, mass, mass, sum_mul, sum_mul]
    apply sum_le_sum
    intro j _
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf j) (ha i j)
  apply (twice ha η hS).le_gfp
  change x ≤ step A η S (step A η S x)
  conv_lhs => rw [← hx]
  exact fun i => one_div_le_one_div_of_le (lt_max_of_lt_left zero_lt_one)
    (max_le_max le_rfl (add_le_add_right (hh i) _))

theorem row_bounds (ha : ∀ i j, 0 ≤ A i j) (hs : ∀ i j, A i j = A j i)
    (hη : 0 < η) (hT : 0 < T) (i : Fin n) :
    row A (weights ha η hT) i ≤ T ∧
    ((weights ha η hT i : ℝ) < 1 → (1-η)*T ≤ row A (weights ha η hT) i) := by
  let x := weights ha η hT
  have hx : step A η T x = x := fixed ha hs hη hT
  have h := update A η hT x i
  rw [hx] at h
  change row A x i ≤ T ∧ ((x i : ℝ) < 1 → (1-η)*T ≤ row A x i)
  unfold row
  constructor
  · have hle := h.trans_le (min_le_left _ _)
    nlinarith only [hle,mul_nonneg (lo x i) (mul_pos hη hT).le]
  intro hlt
  have hlow : 1 ≤ η + mass A x i / T := by
    by_contra! hl
    have hu : (step A η T x i : ℝ) = 1 := by
      change 1 / max 1 (η + mass A x i / T) = 1
      rw [max_eq_left hl.le,div_one]
    rw [hx] at hu
    exact hlt.ne hu
  have hlo := (le_div_iff₀ hT).mp (show 1 - η ≤ mass A x i / T by linarith)
  rw [min_eq_left (by linarith)] at h
  nlinarith only [h, mul_le_mul_of_nonneg_right hlt.le (mul_pos hη hT).le]

end Contact.Balance
