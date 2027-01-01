import ContactSpectralInertia
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 1000000
open Finset Matrix WithLp
open scoped Classical
namespace Contact

def weightedConstraints {n d : ℕ} (p : Fin n → Pt d) (w : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ × (Fin d → ℝ) where
  toFun v := ((∑ i, w i * v i), fun a => ∑ i, w i * v i * p i a)
  map_add' x y := by
    ext a
    · simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib,
        Prod.fst_add]
    · simp only [PiLp.add_apply, Pi.add_apply, mul_add, add_mul,
        Finset.sum_add_distrib, Prod.snd_add]
  map_smul' c x := by
    ext a <;> simp [Finset.mul_sum, mul_assoc, mul_left_comm]

theorem weightedConstraints_fst_zero {n d : ℕ} (p : Fin n → Pt d)
    (w : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hx : weightedConstraints p w x = 0) :
    ∑ i, w i * x i = 0 := by
  have h := congrArg Prod.fst hx
  simpa only [weightedConstraints, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_zero] using h

theorem weightedConstraints_snd_zero {n d : ℕ} (p : Fin n → Pt d)
    (w : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hx : weightedConstraints p w x = 0) (a : Fin d) :
    ∑ i, w i * x i * p i a = 0 := by
  have h := congrArg (fun z : ℝ × (Fin d → ℝ) => z.2 a) hx
  simpa only [weightedConstraints, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_zero,
    Pi.zero_apply] using h

theorem weighted_quad_nonneg_of_constraints {n d : ℕ} (p : Fin n → Pt d)
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, A i j = if i = j then 0 else dist (p i) (p j) ^ 2 - 1)
    (w : Fin n → ℝ)
    (hB : ∀ i j, B i j = w i * A i j * w j)
    (x : EuclideanSpace ℝ (Fin n)) (hx : weightedConstraints p w x = 0) :
    0 ≤ ∑ i, x i * (B *ᵥ (x : Fin n → ℝ)) i := by
  have hzero := weightedConstraints_fst_zero p w x hx
  have hcoord : (∑ a : Fin d, (∑ i, w i * x i * p i a) ^ 2) = 0 := by
    simp [weightedConstraints_snd_zero p w x hx]
  rw [quad_eq_double B (x : Fin n → ℝ),
    weighted_quad_formula p A B hA w (x : Fin n → ℝ) hB hzero, hcoord]
  simp only [mul_zero, sub_zero]
  exact sum_nonneg fun i _ => sq_nonneg _

theorem weighted_quad_le_norm {n d : ℕ} (p : Fin n → Pt d)
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, A i j = if i = j then 0 else dist (p i) (p j) ^ 2 - 1)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hB : ∀ i j, B i j = w i * A i j * w j)
    (x : EuclideanSpace ℝ (Fin n))
    (hx : ∑ i, w i * x i = 0) :
    (∑ i, x i * (B *ᵥ (x : Fin n → ℝ)) i) ≤ ∑ i, (x i) ^ 2 := by
  rw [quad_eq_double B (x : Fin n → ℝ),
    weighted_quad_formula p A B hA w (x : Fin n → ℝ) hB hx]
  have hsq : 0 ≤ (∑ a : Fin d, (∑ i, w i * x i * p i a) ^ 2) :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hweights : (∑ i, (w i * x i) ^ 2) ≤ ∑ i, (x i) ^ 2 := by
    apply sum_le_sum
    intro i _
    have hw2 : w i ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (hw i).1 (sub_nonneg.mpr (hw i).2)]
    calc
      (w i * x i) ^ 2 = (w i) ^ 2 * (x i) ^ 2 := by ring
      _ ≤ 1 * (x i) ^ 2 := mul_le_mul_of_nonneg_right hw2 (sq_nonneg _)
      _ = (x i) ^ 2 := one_mul _
  linarith

theorem weighted_quad_eq_norm_of_constraints_unit {n d : ℕ} (p : Fin n → Pt d)
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, A i j = if i = j then 0 else dist (p i) (p j) ^ 2 - 1)
    (w : Fin n → ℝ)
    (hB : ∀ i j, B i j = w i * A i j * w j)
    (x : EuclideanSpace ℝ (Fin n))
    (hx : weightedConstraints p w x = 0)
    (hunit : ∀ i, x i ≠ 0 → w i = 1) :
    (∑ i, x i * (B *ᵥ (x : Fin n → ℝ)) i) = ∑ i, (x i) ^ 2 := by
  have hzero := weightedConstraints_fst_zero p w x hx
  have hcoord : (∑ a : Fin d, (∑ i, w i * x i * p i a) ^ 2) = 0 := by
    simp [weightedConstraints_snd_zero p w x hx]
  rw [quad_eq_double B (x : Fin n → ℝ),
    weighted_quad_formula p A B hA w (x : Fin n → ℝ) hB hzero, hcoord]
  simp only [mul_zero, sub_zero]
  apply sum_congr rfl
  intro i _
  by_cases hi : x i = 0
  · simp [hi]
  · rw [hunit i hi, one_mul]

theorem weightedConstraints_finrank {n d : ℕ} (_p : Fin n → Pt d)
    (_w : Fin n → ℝ) :
    Module.finrank ℝ (ℝ × (Fin d → ℝ)) = d + 1 := by
  simp [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, add_comm]

def weightedSum {n d : ℕ} (p : Fin n → Pt d) (w : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
  (LinearMap.fst ℝ ℝ (Fin d → ℝ)).comp (weightedConstraints p w)

theorem weightedSum_apply {n d : ℕ} (p : Fin n → Pt d) (w : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : weightedSum p w x = ∑ i, w i * x i := rfl

def outsideCoordinates {n : ℕ} (s : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (↥sᶜ → ℝ) where
  toFun x j := x j
  map_add' x y := by ext j; rfl
  map_smul' c x := by ext j; rfl

def combinedConstraints {n d : ℕ} (p : Fin n → Pt d) (w : Fin n → ℝ)
    (s : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (↥sᶜ → ℝ) × (ℝ × (Fin d → ℝ)) :=
  (outsideCoordinates s).prod (weightedConstraints p w)

theorem combinedConstraints_weighted_zero {n d : ℕ} (p : Fin n → Pt d)
    (w : Fin n → ℝ) (s : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n))
    (hx : combinedConstraints p w s x = 0) : weightedConstraints p w x = 0 := by
  have h := congrArg Prod.snd hx
  simpa [combinedConstraints, LinearMap.prod_apply, Function.prod] using h

theorem combinedConstraints_outside_zero {n d : ℕ} (p : Fin n → Pt d)
    (w : Fin n → ℝ) (s : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n))
    (hx : combinedConstraints p w s x = 0) (i : Fin n) (hi : i ∉ s) :
    x i = 0 := by
  have hi' : i ∈ sᶜ := Finset.mem_compl.mpr hi
  have h := congrArg
    (fun z : (↥sᶜ → ℝ) × (ℝ × (Fin d → ℝ)) => z.1 ⟨i, hi'⟩) hx
  simpa [combinedConstraints, LinearMap.prod_apply, Function.prod,
    outsideCoordinates] using h

theorem combinedConstraints_finrank {n d : ℕ} (_p : Fin n → Pt d)
    (_w : Fin n → ℝ) (s : Finset (Fin n)) :
    Module.finrank ℝ ((↥sᶜ → ℝ) × (ℝ × (Fin d → ℝ))) =
      n - s.card + (d + 1) := by
  simp [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Nat.add_comm]

end Contact
