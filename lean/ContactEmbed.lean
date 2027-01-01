import ContactSimplex
import ContactWeights

/-!
# Embedding the ovoid code in a prescribed Euclidean space
-/

noncomputable section
namespace Contact.Ovoid
open Finset
open scoped Classical
variable {d : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F] {t : F}

def padded {I : Type*} (e : I ↪ Fin d) (f : I → ℝ) : Pt d :=
  WithLp.toLp 2 (Function.extend e f (fun _ => 0))

theorem dist_padded {I : Type*} [Fintype I] (e : I ↪ Fin d) (f g : I → ℝ) :
    dist (padded e f) (padded e g)^2 = ∑ i, (f i - g i)^2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [padded,WithLp.ofLp_toLp,Real.dist_eq,sq_abs]
  symm
  refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
  · intro j hj
    rw [Function.extend_apply' _ _ j hj,Function.extend_apply' _ _ j hj]
    norm_num
  intro i
  rw [e.injective.extend_apply,e.injective.extend_apply]

abbrev Axis (F : Type*) [Field F] := Slot F × Fˣ

theorem axis_card (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (Axis F) = (Fintype.card F - 1) * ((Fintype.card F)^2 + 1) := by
  rw [Fintype.card_prod,Fintype.card_units,Fintype.card_option,Fintype.card_prod,sq,mul_comm]

def raw (e : Axis F ↪ Fin d) (t : F) (w : Msg F) : Pt d :=
  padded e fun ij => symbol (value t w ij.1) ij.2

theorem raw_distance (e : Axis F ↪ Fin d) (t : F) (w v : Msg F) :
    dist (raw e t w) (raw e t v)^2 = 2*(weight t (w-v) : ℝ) := by
  unfold raw weight
  rw [dist_padded,Fintype.sum_prod_type,← sum_boole,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [symbol_dist,value_sub]
  by_cases h : value t w i = value t v i <;> simp [h, sub_eq_zero]

def shortLength (F : Type*) [Fintype F] : ℕ := (Fintype.card F)^2 - Fintype.card F

theorem short_pos (F : Type*) [Field F] [Fintype F] :
    0 < shortLength F := by
  have h := Fintype.one_lt_card (α := F)
  unfold shortLength
  exact Nat.sub_pos_of_lt (by nlinarith)

def realize (e : Axis F ↪ Fin d) (t : F) (w : Msg F) : Pt d :=
  (Real.sqrt (2*(shortLength F:ℝ)))⁻¹ • raw e t w

theorem realized_distance (e : Axis F ↪ Fin d) (t : F) (w v : Msg F) :
    dist (realize e t w) (realize e t v)^2 =
    (weight t (w-v) : ℝ)/(shortLength F:ℝ) := by
  have h : (0:ℝ) < shortLength F := by exact_mod_cast short_pos F
  unfold realize
  rw [dist_smul₀,mul_pow,raw_distance,Real.norm_eq_abs,sq_abs,inv_pow,
      Real.sq_sqrt (by positivity)]
  field_simp

theorem geometry (e : Axis F ↪ Fin d) (hF : ringChar F ≠ 2) (h2 : (2:F) ≠ 0)
    (ht : quadraticChar F t = -1) {w v : Msg F} (h : w ≠ v) :
    1 ≤ dist (realize e t w) (realize e t v) ∧
    (dist (realize e t w) (realize e t v) = 1 ↔ ¬ rare t (w-v)) := by
  have he := realized_distance e t w v
  rw [two_weights hF h2 ht (w-v) (sub_ne_zero.mpr h)] at he
  have hp : (0:ℝ) < shortLength F := by exact_mod_cast short_pos F
  have hnn := dist_nonneg (x := realize e t w) (y := realize e t v)
  by_cases hrare : rare t (w-v)
  · rw [if_pos hrare] at he
    have hm : shortLength F < Fintype.card F ^ 2 := by
      have hq := Fintype.card_pos (α := F)
      have hsq := short_pos F
      unfold shortLength at hsq ⊢
      omega
    have hgt : 1 < dist (realize e t w) (realize e t v)^2 := by
      rw [he]
      exact (one_lt_div hp).mpr (by exact_mod_cast hm)
    exact ⟨by nlinarith,iff_of_false (by nlinarith) (not_not.mpr hrare)⟩
  rw [if_neg hrare] at he
  change dist (realize e t w) (realize e t v)^2 = (shortLength F:ℝ)/(shortLength F:ℝ) at he
  rw [div_self hp.ne'] at he
  have hd : dist (realize e t w) (realize e t v) = 1 := by nlinarith
  exact ⟨hd.ge,iff_of_true hd hrare⟩

end Contact.Ovoid
