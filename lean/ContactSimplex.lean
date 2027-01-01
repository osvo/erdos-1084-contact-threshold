import ContactBasic
import Mathlib.Tactic

/-!
# A regular simplex on q symbols in q−1 coordinates
-/

noncomputable section
namespace Contact.Ovoid
open Finset

def tip (q : ℕ) : ℝ := -1 / (1+Real.sqrt q)

theorem tip_id {q : ℕ} (hq : 0 < q) :
    ((q-1 : ℕ) : ℝ) * (tip q)^2 + (1-2*tip q) = 2 := by
  rw [Nat.cast_pred hq, tip]
  have h : (1:ℝ) + Real.sqrt q ≠ 0 := by positivity
  field_simp
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)]

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def symbol (a : F) (i : Fˣ) : ℝ :=
  if h : a = 0 then tip (Fintype.card F) else if i = Units.mk0 a h then 1 else 0

theorem symbol_zero (v : Fˣ) :
    (∑ i : Fˣ, (tip (Fintype.card F) - (if i = v then (1:ℝ) else 0))^2) = 2 := by
  let c := tip (Fintype.card F)
  have h (i : Fˣ) : (tip (Fintype.card F) - (if i = v then (1:ℝ) else 0))^2 =
      c^2 + (if i = v then 1-2*c else 0) := by
    dsimp [c]
    split <;> ring
  simp only [h, sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_units,
    sum_ite_eq',mem_univ,if_true]
  exact tip_id Fintype.card_pos

theorem symbol_pair (u v : Fˣ) (hne : u ≠ v) :
    (∑ i : Fˣ, ((if i = u then (1:ℝ) else 0) - (if i = v then (1:ℝ) else 0))^2) = 2 := by
  have h (i : Fˣ) :
      ((if i = u then (1:ℝ) else 0) - (if i = v then (1:ℝ) else 0))^2 =
      (if i = u then (1:ℝ) else 0) + (if i = v then (1:ℝ) else 0) := by
    by_cases hi : i = u
    · subst i; simp [hne]
    by_cases hi' : i = v <;> norm_num [hi,hi',Ne.symm hne]
  simp only [h, sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  norm_num

theorem symbol_dist (a b : F) :
    (∑ i : Fˣ, (symbol a i - symbol b i)^2) = if a = b then 0 else 2 := by
  by_cases he : a = b
  · simp [he]
  rw [if_neg he]
  by_cases ha : a = 0
  · subst a
    simp only [symbol,dif_neg (Ne.symm he)]
    exact symbol_zero _
  by_cases hb : b = 0
  · subst b
    simp only [symbol,dif_neg ha,dif_pos True.intro]
    apply Eq.trans _ (symbol_zero (Units.mk0 a ha))
    exact sum_congr rfl fun _ _ => by ring
  simp only [symbol,dif_neg ha,dif_neg hb]
  exact symbol_pair _ _ (fun h => he (congrArg Units.val h))

end Contact.Ovoid
