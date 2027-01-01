import ContactProjWeight

/-!
# Counting shortest differences
-/

noncomputable section
namespace Contact.Projected
open Finset
open scoped Classical
variable {d b : ℕ} {F E K : Type} [Field F] [Field E] [Field K]
  [Fintype F] [Fintype E] [Fintype K] [Algebra F E]

def hit (π : F →+ K) (b : ℕ) (w : Msg F E K) : ℝ :=
  if wt π b w = spanSq F b then 1 else 0

theorem hits_quadratic (hE : Module.finrank F E = 2) (hQ : NormFibres F E)
    (π : F →+ K) (hπ : Function.Surjective π)
    (hb : Fintype.card F = Fintype.card K * b)
    {a : F} (ha : a ≠ 0) (l : E →ₗ[F] F) :
    (∑ c : K, hit π b (a,l,c)) = (Fintype.card K:ℝ)-1 := by
  obtain ⟨u,hu⟩ := quadratic_weight hE hQ π hπ hb ha l
  have h (c : K) : hit π b (a,l,c) = 1 - if c = u then 1 else 0 := by
    have hp : (Fintype.card F:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    by_cases hc : c = u <;> simp [hit,hu,hc,hp]
  simp only [h,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
    sum_ite_eq',mem_univ,if_true]

variable [Fintype (E →ₗ[F] F)]

theorem hits_by_a (hE : Module.finrank F E = 2) (hQ : NormFibres F E)
    (π : F →+ K) (hπ : Function.Surjective π)
    (hb : Fintype.card F = Fintype.card K * b) (a : F) :
    (Fintype.card F:ℝ)^2 * ((Fintype.card K:ℝ)-1) +
        (if a = 0 then (Fintype.card F:ℝ)^2 - Fintype.card K else 0) ≤
      ∑ l : E →ₗ[F] F, ∑ c : K, hit π b (a,l,c) := by
  by_cases ha : a = 0
  · subst a
    have h (l : E →ₗ[F] F) :
        (Fintype.card K:ℝ) - (if l = 0 then (Fintype.card K:ℝ) else 0) ≤
        ∑ c : K, hit π b ((0:F),l,c) := by
      by_cases hl : l = 0
      · rw [if_pos hl, sub_self]
        exact sum_nonneg fun c _ => by unfold hit; split <;> norm_num
      simp [hit,linear_weight hE π hπ hb hl,hl]
    refine le_trans ?_ (sum_le_sum (fun l _ => h l))
    simp only [if_true,sum_sub_distrib,sum_const,card_univ,dual_card hE,nsmul_eq_mul,
      sum_ite_eq',mem_univ,Nat.cast_pow]
    exact le_of_eq (by ring)
  simp only [if_neg ha,add_zero,hits_quadratic hE hQ π hπ hb ha,sum_const,nsmul_eq_mul,
    card_univ,dual_card hE,Nat.cast_pow,le_refl]

theorem hits_lower (hE : Module.finrank F E = 2) (hQ : NormFibres F E)
    (π : F →+ K) (hπ : Function.Surjective π)
    (hb : Fintype.card F = Fintype.card K * b) :
    (Fintype.card F:ℝ)^3 * ((Fintype.card K:ℝ)-1) ≤
    ∑ w : Msg F E K, hit π b w := by
  have h := sum_le_sum (s := (univ : Finset F)) (fun a _ => hits_by_a hE hQ π hπ hb a)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,sum_ite_eq',mem_univ,if_true] at h
  have hk : Fintype.card K ≤ Fintype.card F := Fintype.card_le_of_surjective _ hπ
  have hsq : Fintype.card K ≤ Fintype.card F ^ 2 :=
    hk.trans (Nat.le_self_pow (by norm_num) _)
  have hk' : (Fintype.card K : ℝ) ≤ (Fintype.card F : ℝ)^2 := by exact_mod_cast hsq
  unfold Msg
  simp only [Fintype.sum_prod_type]
  apply le_trans _ h
  linarith

end Contact.Projected
