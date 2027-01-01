import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

/-!
# Level sizes of an anisotropic binary quadratic form

This is the elementary counting step for the classical elliptic-quadric code.
-/

noncomputable section
namespace Contact.Ovoid
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {t b : F}

def level (t b : F) : Finset (F × F) :=
  univ.filter fun z => z.1^2 - t*z.2^2 = b

theorem not_zero (ht : quadraticChar F t = -1) : t ≠ 0 := by
  intro h
  simp [h] at ht

theorem anisotropic (ht : quadraticChar F t = -1) {x y : F} (h : x^2 - t*y^2 = 0) :
    x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · simpa [hy] using h
  have hns := quadraticChar_neg_one_iff_not_isSquare.mp ht
  exfalso
  apply hns
  refine ⟨x/y,?_⟩
  rw [← sq,div_pow, eq_div_iff (pow_ne_zero 2 hy)]
  exact (sub_eq_zero.mp h).symm

theorem zero_level (ht : quadraticChar F t = -1) : (level t 0).card = 1 := by
  have he : level t 0 = {(0,0)} := by
    ext z
    simp only [level,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro h
      exact Prod.ext (anisotropic ht h).1 (anisotropic ht h).2
    · rintro rfl
      simp
  rw [he,card_singleton]

theorem split_level (h2 : (2:F) ≠ 0) (hb : b ≠ 0) :
    (level 1 b).card = Fintype.card F - 1 := by
  have he : ((univ : Finset F).erase 0).card = Fintype.card F - 1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ]
  rw [← he]
  have hl (z : F × F) (hz : z ∈ level 1 b) : (z.1+z.2)*(z.1-z.2) = b := by
    have h := (mem_filter.mp hz).2
    rw [← h]
    ring
  have hx (z : F × F) (hz : z ∈ level 1 b) : z.1+z.2 ≠ 0 := by
    exact left_ne_zero_of_mul (ne_of_eq_of_ne (hl z hz) hb)
  refine card_bij (fun z _ => z.1+z.2)
    (fun z hz => mem_erase.mpr ⟨hx z hz, mem_univ _⟩) ?_ ?_
  · intro a ha c hc heq
    have h' : a.1-a.2 = c.1-c.2 := by
      apply mul_left_cancel₀ (hx a ha)
      rw [hl a ha,heq,hl c hc]
    apply Prod.ext
    · apply mul_left_cancel₀ h2
      linear_combination heq + h'
    · apply mul_left_cancel₀ h2
      linear_combination heq - h'
  intro u hu
  have hu0 := (mem_erase.mp hu).1
  refine ⟨((u+b/u)/2,(u-b/u)/2),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · dsimp
    field_simp
    ring
  · dsimp
    field_simp
    ring

theorem roots_sum (hF : ringChar F ≠ 2) (hb : t ≠ 0) (b : F) :
    ((level t b).card : ℤ) =
      ∑ x : F, (quadraticChar F ((x^2-b)/t)+1) := by
  unfold level
  rw [← sum_boole, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [← quadraticChar_card_sqrts hF,Set.toFinset_ofPred,← sum_boole]
  refine sum_congr rfl fun y _ => ?_
  have he : (x,y).1^2 - t*(x,y).2^2 = b ↔ y^2 = (x^2-b)/t := by
    rw [eq_div_iff hb]
    dsimp
    constructor <;> intro h <;> linear_combination -h
  simp only [he]

theorem nonsplit_level (hF : ringChar F ≠ 2) (h2 : (2:F) ≠ 0)
    (ht : quadraticChar F t = -1) (hb : b ≠ 0) :
    (level t b).card = Fintype.card F + 1 := by
  have he : ((level t b).card : ℤ) + (level 1 b).card = 2 * (Fintype.card F : ℤ) := by
    rw [roots_sum hF (not_zero ht),roots_sum hF one_ne_zero,← sum_add_distrib]
    calc
      _ = ∑ _x : F, (2:ℤ) := by
        refine sum_congr rfl fun x _ => ?_
        have hmul := map_mul (quadraticChar F) t ((x^2-b)/t)
        rw [mul_div_cancel₀ _ (not_zero ht),ht] at hmul
        rw [div_one]
        linarith
      _ = _ := by simp [mul_comm]
  rw [split_level h2 hb] at he
  have hcard : 0 < Fintype.card F := Fintype.card_pos
  omega

end Contact.Ovoid
