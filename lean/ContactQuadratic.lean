import Mathlib

open Finset
open scoped Classical

namespace Contact.QNorm

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
  [Algebra F E]

private lemma cardE (h2 : Module.finrank F E = 2) :
    Fintype.card E = Fintype.card F ^ 2 := by
  rw [Module.card_eq_pow_finrank (K := F) (V := E), h2]

private lemma frob2 (h2 : Module.finrank F E = 2) (z : E) :
    z ^ (Fintype.card F ^ 2) = z := by
  rw [← cardE h2]
  exact FiniteField.pow_card z

private lemma norm_formula (h2 : Module.finrank F E = 2) (z : E) :
    algebraMap F E (Algebra.norm F z) = z * z ^ Fintype.card F := by
  simpa [h2, Finset.prod_range_succ] using FiniteField.algebraMap_norm_eq_prod_pow F E z

private lemma trace_formula (h2 : Module.finrank F E = 2) (z : E) :
    algebraMap F E (Algebra.trace F E z) = z + z ^ Fintype.card F := by
  simpa [h2, Finset.sum_range_succ] using FiniteField.algebraMap_trace_eq_sum_pow F E z

private lemma norm_add (h2 : Module.finrank F E = 2) (z w : E) :
    Algebra.norm F (z + w) - Algebra.norm F z - Algebra.norm F w =
      Algebra.trace F E (z * w ^ Fintype.card F) := by
  apply (algebraMap F E).injective
  rw [map_sub, map_sub, norm_formula h2, norm_formula h2, norm_formula h2,
    trace_formula h2]
  have hF := map_add (FiniteField.frobeniusAlgHom F E) z w
  change (z + w) ^ Fintype.card F = z ^ Fintype.card F + w ^ Fintype.card F at hF
  rw [hF]
  have hPow := map_mul (FiniteField.frobeniusAlgHom F E) z (w ^ Fintype.card F)
  change (z * w ^ Fintype.card F) ^ Fintype.card F =
    z ^ Fintype.card F * (w ^ Fintype.card F) ^ Fintype.card F at hPow
  rw [hPow, ← pow_mul, ← pow_two, frob2 h2]
  ring

private lemma complete_square (h2 : Module.finrank F E = 2)
    (a : F) (ha : a ≠ 0) (l : E →ₗ[F] F) :
    ∃ w : E, ∀ z : E,
      a * Algebra.norm F z + l z =
        a * Algebra.norm F (z + w) - a * Algebra.norm F w := by
  let B := Algebra.traceForm F E
  let b : E := (B.toDual (traceForm_nondegenerate F E)).symm (a⁻¹ • l)
  let w : E := b ^ Fintype.card F
  refine ⟨w, ?_⟩
  intro z
  have hb : Algebra.trace F E (z * b) = a⁻¹ * l z := by
    have H := LinearMap.BilinForm.apply_toDual_symm_apply
      (B := B) (hB := traceForm_nondegenerate F E) (a⁻¹ • l) z
    simpa only [B, Algebra.traceForm_apply, LinearMap.smul_apply,
      smul_eq_mul, mul_comm, b] using H
  have hw : w ^ Fintype.card F = b := by
    simp [w, ← pow_mul, ← pow_two, frob2 h2]
  have hn := norm_add h2 z w
  rw [hw] at hn
  rw [hb] at hn
  have hlin : a * (a⁻¹ * l z) = l z := by field_simp
  linear_combination -a * hn - hlin

omit [Fintype F] in
private lemma norm_fibers_equal (s t : F) (hs : s ≠ 0) (ht : t ≠ 0) :
    (Finset.univ.filter fun z : E => Algebra.norm F z = s).card =
    (Finset.univ.filter fun z : E => Algebra.norm F z = t).card := by
  obtain ⟨u, hu⟩ := FiniteField.norm_surjective F E (t / s)
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero] at hu
    exact (div_ne_zero ht hs) hu.symm
  apply Finset.card_equiv (Equiv.mulLeft₀ u hu0)
  intro z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change Algebra.norm F z = s ↔ Algebra.norm F (u * z) = t
  rw [map_mul, hu]
  constructor
  · intro hz; rw [hz]; exact div_mul_cancel₀ t hs
  · intro hz
    exact (mul_left_cancel₀ (div_ne_zero ht hs))
      (hz.trans (div_mul_cancel₀ t hs).symm)

omit [Fintype F] in
private lemma norm_zero_fiber :
    (Finset.univ.filter fun z : E => Algebra.norm F z = 0).card = 1 := by
  simp only [Algebra.norm_eq_zero_iff]
  have h : (Finset.univ.filter fun z : E => z = 0) = {0} := by
    ext z
    simp
  rw [h]
  simp

private lemma norm_fiber_card (h2 : Module.finrank F E = 2) (t : F) :
    (Finset.univ.filter fun z : E => Algebra.norm F z = t).card =
      if t = 0 then 1 else Fintype.card F + 1 := by
  let f : F → ℕ := fun t => (Finset.univ.filter fun z : E => Algebra.norm F z = t).card
  have hsum : Fintype.card E = ∑ t ∈ (Finset.univ : Finset F), f t := by
    simpa [f] using (Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset E)) (t := (Finset.univ : Finset F))
      (f := fun z : E => Algebra.norm F z) (by intro z hz; simp))
  have hnonzero : ∀ t : F, t ≠ 0 → f t = f 1 := by
    intro t ht
    exact norm_fibers_equal t 1 ht one_ne_zero
  have hsum' : (∑ t ∈ (Finset.univ.erase (0 : F)), f t) =
      (Fintype.card F - 1) * f 1 := by
    calc
      _ = ∑ _t ∈ (Finset.univ.erase (0 : F)), f 1 := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hnonzero x (Finset.ne_of_mem_erase hx)
      _ = (Fintype.card F - 1) * f 1 := by simp
  have hzero : f 0 = 1 := norm_zero_fiber (F := F) (E := E)
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hcard : Fintype.card E = Fintype.card F ^ 2 := cardE h2
  have hcalc : Fintype.card F ^ 2 =
      (Fintype.card F - 1) * f 1 + 1 := by
    rw [← hcard, hsum, ← Finset.sum_erase_add (Finset.univ : Finset F) f
      (Finset.mem_univ (0 : F)), hsum', hzero]
  have hmul : (Fintype.card F - 1) * f 1 =
      (Fintype.card F - 1) * (Fintype.card F + 1) := by
    have hbase : Fintype.card F - 1 + 1 = Fintype.card F := by omega
    nlinarith [hbase]
  have hone : f 1 = Fintype.card F + 1 := by
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  by_cases ht : t = 0
  · subst t; simpa [f] using hzero
  · simp [f, ht, hnonzero t ht, hone]

theorem fiber_card (h2 : Module.finrank F E = 2)
    (a : F) (ha : a ≠ 0) (l : E →ₗ[F] F) :
    ∃ c : F, ∀ t : F,
      (Finset.univ.filter fun z : E => a * Algebra.norm F z + l z = t).card =
        if t = c then 1 else Fintype.card F + 1 := by
  obtain ⟨w, hw⟩ := complete_square h2 a ha l
  let c : F := -(a * Algebra.norm F w)
  refine ⟨c, ?_⟩
  have hcomp (z : E) :
      a * Algebra.norm F z + l z = a * Algebra.norm F (z + w) + c := by
    simpa [c, sub_eq_add_neg] using hw z
  intro t
  have htrans :
      (Finset.univ.filter fun z : E => a * Algebra.norm F z + l z = t).card =
      (Finset.univ.filter fun z : E => Algebra.norm F z = a⁻¹ * (t - c)).card := by
    apply Finset.card_equiv (Equiv.addRight w)
    intro z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hcomp z]
    constructor
    · intro hz
      have heq : a * Algebra.norm F (z + w) = t - c := eq_sub_of_add_eq hz
      calc
        Algebra.norm F (z + w) = a⁻¹ * (a * Algebra.norm F (z + w)) := by field_simp
        _ = a⁻¹ * (t - c) := by rw [heq]
    · intro hz
      change Algebra.norm F (z + w) = a⁻¹ * (t - c) at hz
      rw [hz]
      field_simp
      ring
  rw [htrans, norm_fiber_card h2]
  simp [inv_ne_zero ha, sub_eq_zero]

end Contact.QNorm
