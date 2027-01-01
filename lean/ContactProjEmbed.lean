import ContactProjFiber

/-!
# Realization with a shorter alphabet and a weighted final letter
-/

noncomputable section
namespace Contact.Projected
open Finset
open scoped Classical
variable {d b : ℕ} {F E K : Type} [Field F] [Field E] [Field K]
  [Fintype F] [Fintype E] [Fintype K] [Algebra F E]

abbrev Axis (F E K : Type) [Field F] [Field K] := (E × Kˣ) ⊕ Fˣ

def coords (π : F →+ K) (b : ℕ) (w : Msg F E K) : Axis F E K → ℝ
  | .inl (z,i) => Ovoid.symbol (entry π w z) i
  | .inr j => Real.sqrt b * Ovoid.symbol w.1 j

def raw (π : F →+ K) (b : ℕ) (e : Axis F E K ↪ Fin d) (w : Msg F E K) :=
  Ovoid.padded e (coords π b w)

def wt (π : F →+ K) (b : ℕ) (w : Msg F E K) : ℝ :=
  (Fintype.card E : ℝ) - zeros π w + if w.1 = 0 then 0 else (b:ℝ)

theorem detail (π : F →+ K) (b : ℕ) (e : Axis F E K ↪ Fin d) (w v : Msg F E K) :
    dist (raw π b e w) (raw π b e v) ^ 2 = 2 * wt π b (w-v) := by
  let g : Axis F E K → ℝ := fun t => (coords π b w t - coords π b v t)^2
  have h1 (z : E) :
      (∑ i : Kˣ, g (Sum.inl (z,i))) =
      2 - 2 * (if entry π (w-v) z = 0 then (1:ℝ) else 0) := by
    simp only [g,coords,Ovoid.symbol_dist,entry_sub,sub_eq_zero]
    split <;> norm_num
  have h2 : (∑ i : Fˣ, g (Sum.inr i)) =
      2 * (if (w-v).1 = 0 then (0:ℝ) else (b:ℝ)) := by
    have he (i : Fˣ) : g (Sum.inr i) =
        (b:ℝ) * (Ovoid.symbol w.1 i - Ovoid.symbol v.1 i)^2 := by
      dsimp only [g,coords]
      rw [← mul_sub,mul_pow,Real.sq_sqrt (Nat.cast_nonneg b)]
    simp only [he,← mul_sum,Ovoid.symbol_dist,Prod.fst_sub,sub_eq_zero]
    split <;> ring
  rw [raw,raw,Ovoid.dist_padded]
  change (∑ i, g i) = _
  rw [Fintype.sum_sum_type,h2,Fintype.sum_prod_type]
  simp only [h1,sum_sub_distrib,← mul_sum,sum_boole,sum_const,nsmul_eq_mul,card_univ,wt,zeros]
  ring

def spanSq (F : Type) [Fintype F] (b : ℕ) : ℝ :=
  (Fintype.card F:ℝ)^2 - b * (Fintype.card F:ℝ)

omit [Fintype E] [Fintype K] [Algebra F E] in
theorem spanSq_pos (hb : b < Fintype.card F) : 0 < spanSq F b := by
  have h : (b:ℝ) < Fintype.card F := by exact_mod_cast hb
  unfold spanSq
  nlinarith [mul_pos (sub_pos.mpr h) (by exact_mod_cast Fintype.card_pos (α := F) : 0 < (Fintype.card F : ℝ))]

def realize (π : F →+ K) (b : ℕ) (e : Axis F E K ↪ Fin d) (w : Msg F E K) :=
  (Real.sqrt (2 * spanSq F b))⁻¹ • raw π b e w

theorem distance (π : F →+ K) (hb : b < Fintype.card F)
    (e : Axis F E K ↪ Fin d) (w v : Msg F E K) :
    dist (realize π b e w) (realize π b e v)^2 = wt π b (w-v) / spanSq F b := by
  have hs := spanSq_pos hb
  unfold realize
  rw [dist_smul₀,mul_pow,detail,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt (by positivity)]
  field_simp

end Contact.Projected
