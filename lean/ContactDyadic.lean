import ContactProjBinary

/-!
# Choosing the two powers of two at a prescribed size
-/

noncomputable section
namespace Contact.Projected
open Finset
open scoped Classical

theorem dyadic {x : ℝ} {d n : ℕ} (hx : 1 ≤ x) (hdx : (d:ℝ) ≤ x^3)
    (hn : 2*(n:ℝ) ≤ x*d) (hd : 8*x^2 < (d:ℝ)) :
    ∃ m s : ℕ, 0 < s ∧ s ≤ m ∧
      (2^m)^2*(2^s-1) + (2^m-1) ≤ d ∧ n ≤ (2^m)^3 * 2^s ∧
      (d:ℝ) ≤ 8*x^2*(2:ℝ)^s := by
  obtain ⟨l,hl,hxq⟩ := exists_nat_pow_near hx (show (1:ℝ) < 2 by norm_num)
  let m := l+1
  let q : ℝ := 2^m
  have hq : x < q := hxq
  have hq' : q ≤ 2*x := by unfold q m; rw [pow_succ]; linarith
  have hp : 0 < q := by linarith
  have hq2 : q^2 ≤ 4*x^2 := by nlinarith [pow_le_pow_left₀ hp.le hq' 2]
  have hy : 2 < (d:ℝ)/q^2 := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨s,hs,hs'⟩ := exists_nat_pow_near (show 1 ≤ (d:ℝ)/q^2 by linarith)
    (show (1:ℝ) < 2 by norm_num)
  rw [pow_succ (2:ℝ) s] at hs'
  have hs0 : 0 < s := by
    by_contra! hz
    rw [show s = 0 by omega, pow_zero] at hs'
    linarith
  have hlower := (le_div_iff₀ (by positivity : 0 < q^2)).mp hs
  have hupper := (div_lt_iff₀ (by positivity : 0 < q^2)).mp hs'
  have hsm : s ≤ m := by
    by_contra! hms
    have hc : q < (2:ℝ)^s := pow_lt_pow_right₀ (by norm_num) hms
    have h1 := mul_lt_mul_of_pos_right hc (pow_pos hp 2)
    have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ x) hq.le 3
    linarith
  refine ⟨m,s,hs0,hsm,?_,?_,?_⟩
  · have hnat : (2^m)^2 * 2^s ≤ d := by
      unfold q at hlower
      rw [mul_comm] at hlower
      exact_mod_cast hlower
    have h1 : (2:ℕ)^m - 1 ≤ (2^m)^2 :=
      (Nat.sub_le _ _).trans (Nat.le_self_pow (by decide) _)
    apply le_trans _ hnat
    have hh : 1 ≤ (2:ℕ)^s := Nat.one_le_pow s 2 (by decide)
    rw [← Nat.sub_add_cancel hh, Nat.add_sub_cancel, Nat.mul_add, mul_one]
    exact Nat.add_le_add_left h1 _
  · have hd0 : 0 ≤ (d:ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hq.le hd0
    have h2 := mul_lt_mul_of_pos_left hupper hp
    have h3 : (n:ℝ) ≤ q^3 * 2^s := by linarith
    unfold q at h3
    exact_mod_cast h3
  · have h1 := mul_le_mul_of_nonneg_left hq2 (by positivity : 0 ≤ (2:ℝ)^s)
    linarith

theorem dyadic_bound (hQ : NormProperty) {x : ℝ} {d n : ℕ}
    (hx : 1 ≤ x) (hdx : (d:ℝ) ≤ x^3) (hn : 2*(n:ℝ) ≤ x*d) (hd : 0 < d) :
    deficit d n ≤ (8*x^2 / (d:ℝ)) * (n.choose 2 : ℝ) := by
  have hd' : 0 < (d:ℝ) := by positivity
  rcases le_or_gt (d:ℝ) (8*x^2) with h|h
  · unfold deficit
    apply le_trans (sub_le_self _ (Nat.cast_nonneg _))
    exact le_mul_of_one_le_left (by positivity) ((one_le_div hd').mpr h)
  obtain ⟨m,s,hp,hs,hm,hnm,hcoeff⟩ := dyadic hx hdx hn h
  apply (binary_bound hQ m s d n hp hs hm hnm).trans
  rw [div_eq_inv_mul, inv_eq_one_div]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (div_le_div_iff₀ (by positivity) hd').mpr (by simpa using hcoeff)

end Contact.Projected
