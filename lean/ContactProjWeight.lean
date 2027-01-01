import ContactProjEmbed

/-!
# Contact classification for the projected alphabet
-/

noncomputable section
namespace Contact.Projected
open Finset
open scoped Classical
variable {d b : ℕ} {F E K : Type} [Field F] [Field E] [Field K]
  [Fintype F] [Fintype E] [Fintype K] [Algebra F E]

theorem size_E (hE : Module.finrank F E = 2) :
    Fintype.card E = Fintype.card F ^ 2 := by
  rw [Module.card_eq_pow_finrank (K := F),hE]

theorem dual_card (hE : Module.finrank F E = 2) [Fintype (E →ₗ[F] F)] :
    Fintype.card (E →ₗ[F] F) = Fintype.card F ^ 2 := by
  rw [Module.card_eq_pow_finrank (K := F),Module.finrank_linearMap,hE,Module.finrank_self,mul_one]

theorem word_card [Fintype (E →ₗ[F] F)] (hE : Module.finrank F E = 2) (K : Type) [Fintype K] :
    Fintype.card (Msg F E K) = Fintype.card F ^ 3 * Fintype.card K := by
  simp only [Msg,Fintype.card_prod,dual_card hE]
  ring

theorem axis_card (hE : Module.finrank F E = 2) (K : Type) [Field K] [Fintype K] :
    Fintype.card (Axis F E K) =
      Fintype.card F^2 * (Fintype.card K-1) + (Fintype.card F-1) := by
  simp only [Axis,Fintype.card_sum,Fintype.card_prod,Fintype.card_units,size_E hE]

theorem linear_weight (hE : Module.finrank F E = 2)
    (π : F →+ K) (hπ : Function.Surjective π)
    (hb : Fintype.card F = Fintype.card K * b)
    {l : E →ₗ[F] F} (hl : l ≠ 0) (c : K) :
    wt π b ((0:F),l,c) = spanSq F b := by
  unfold wt
  rw [zeros_linear hE π hπ hb hl c,size_E hE]
  simp [spanSq]

theorem quadratic_weight (hE : Module.finrank F E = 2) (hQ : NormFibres F E)
    (π : F →+ K) (hπ : Function.Surjective π)
    (hb : Fintype.card F = Fintype.card K * b)
    {a : F} (ha : a ≠ 0) (l : E →ₗ[F] F) :
    ∃ u : K, ∀ c : K, wt π b (a,l,c) =
      spanSq F b + if c = u then (Fintype.card F : ℝ) else 0 := by
  obtain ⟨u,hu⟩ := zeros_quadratic hQ π hπ hb ha l
  refine ⟨u,fun c => ?_⟩
  have h := congrArg (Nat.cast : ℕ → ℝ) (hu c)
  simp only [wt,spanSq,ha,if_false,size_E hE,Nat.cast_pow]
  by_cases hc : c = u <;> simp only [hc,↓reduceIte] at h ⊢ <;>
    push_cast at h <;> linarith

theorem wt_lower (hE : Module.finrank F E = 2) (hQ : NormFibres F E)
    (π : F →+ K) (hπ : Function.Surjective π)
    (hb : Fintype.card F = Fintype.card K * b)
    (w : Msg F E K) (hw : w ≠ 0) :
    spanSq F b ≤ wt π b w := by
  obtain ⟨a,l,c⟩ := w
  by_cases ha : a = 0
  · subst a
    by_cases hl : l = 0
    · subst l
      have hc : c ≠ 0 := by
        intro he
        subst c
        exact hw rfl
      have hz : zeros π ((0:F),(0:E →ₗ[F] F),c) = 0 := by
        simp [zeros,entry,hc]
      rw [wt,hz,size_E hE]
      simp [spanSq,mul_nonneg]
    exact (linear_weight hE π hπ hb hl c).ge
  obtain ⟨u,hu⟩ := quadratic_weight hE hQ π hπ hb ha l
  rw [hu]
  split <;> simp

end Contact.Projected
