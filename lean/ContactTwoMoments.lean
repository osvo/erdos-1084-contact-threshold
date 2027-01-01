import ContactCenter
import ContactCubeSum
import ContactTrim
import ContactMissing

/-!
# A finite deficit bound from the second and third entrywise moments
-/

noncomputable section
namespace Contact.Sparse
open Finset
open scoped Classical
variable {n d : ℕ} {t : ℝ}

def remainder (d n : ℕ) (t : ℝ) : ℝ := max 0 (((1-t)*n-1)^2-d*(n:ℝ))

theorem two_moments (p : Fin n → Pt d)
    (hn : 2 ≤ n) (ha : ∀ i j, 0 ≤ gapMatrix p i j)
    (ht : 0 < t) (ht' : t ≤ 1/32)
    (hm : ((supportPairs (gapMatrix p)).card:ℝ) ≤ t^2*n^2) :
    remainder d n t ^ 3 * (1-12*t-32*t^2)^2 ≤
      (supportPairs (gapMatrix p)).card * (d:ℝ)^3*n^2 * (1+12*t)^6 := by
  obtain ⟨N,q,hN,hl,hh,hA,hr,hs⟩ := trimmed p (by omega) ha ht (by linarith) hm
  let A := gapMatrix q
  obtain ⟨h2,h3⟩ := centered_gap q hN hA
  have hdg (i : Fin N) : A i i = 0 := by simp [A,gapMatrix]
  have hu := gap_small q hN (show 2*(2*t) < 1 by linarith) hr
  have hcube := sum_cube hA hdg (gap_symm q) hu hN (by positivity : 0 ≤ 2*t) hr h3
  have hh' : (N:ℝ) ≤ n := by exact_mod_cast hh
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hm0 : 0 ≤ (1-t)*n - 1 := by
    linarith [mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α := ℝ) n)]
  have h2' : remainder d n t ≤ d * (∑ i, ∑ j, A i j ^ 2) := by
    apply max_le (by positivity)
    change ((N:ℝ)-1)^2 ≤ (d:ℝ) * ((N:ℝ) + ∑ i, ∑ j, A i j ^ 2) at h2
    linarith only [h2,mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg (α := ℝ) d),
      pow_le_pow_left₀ hm0 (sub_le_sub_right hl 1) 2]
  have h3' : (1-12*t-32*t^2) * (∑ i, ∑ j, A i j ^ 3) ≤ n * (1+12*t)^3 := by
    have hb : (N:ℝ)*(1+6*(2*t))^3 ≤ n*(1+6*(2*t))^3 :=
      mul_le_mul_of_nonneg_right hh' (by positivity)
    change (1-6*(2*t)-8*(2*t)^2) * (∑ i, ∑ j, A i j ^ 3) ≤ _ at hcube
    linarith only [hcube,hb]
  have h0 : 0 ≤ 1-12*t-32*t^2 := by
    nlinarith [pow_le_pow_left₀ ht.le ht' 2]
  have hpc : 0 ≤ ∑ i, ∑ j, A i j ^ 3 := sum_nonneg fun i _ =>
    sum_nonneg fun j _ => pow_nonneg (hA i j) _
  have hsup : ((supportPairs A).card:ℝ) ≤ (supportPairs (gapMatrix p)).card := by
    exact_mod_cast hs
  have hrem : 0 ≤ remainder d n t := le_max_left _ _
  have hsum := (support_cubed A hA).trans (mul_le_mul_of_nonneg_right hsup (sq_nonneg _))
  calc
    _ ≤ (d * (∑ i, ∑ j, A i j ^ 2))^3 * (1-12*t-32*t^2)^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hrem h2' 3) (sq_nonneg _)
    _ = (d:ℝ)^3 * (∑ i, ∑ j, A i j ^ 2)^3 * (1-12*t-32*t^2)^2 := by ring
    _ ≤ (d:ℝ)^3 * ((supportPairs (gapMatrix p)).card * (∑ i, ∑ j, A i j ^ 3)^2) *
        (1-12*t-32*t^2)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity)) (sq_nonneg _)
    _ = (supportPairs (gapMatrix p)).card * (d:ℝ)^3 *
        ((1-12*t-32*t^2) * (∑ i, ∑ j, A i j ^ 3))^2 := by ring
    _ ≤ (supportPairs (gapMatrix p)).card * (d:ℝ)^3 * (n * (1+12*t)^3)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg h0 hpc) h3' 2) (by positivity)
    _ = _ := by ring

theorem two_moments_deficit (hd : 0 < d) (hn : 2 ≤ n)
    (ht : 0 < t) (ht' : t ≤ 1/32) (hm : 2 * deficit d n ≤ t^2*n^2) :
    remainder d n t ^ 3 * (1-12*t-32*t^2)^2 ≤
      2 * deficit d n * (d:ℝ)^3*n^2 * (1+12*t)^6 := by
  obtain ⟨s,hs,hcard,he⟩ := attained hd n
  let e : Fin n ≃ s := (equivFinOfCardEq hcard).symm
  let p : Fin n → Pt d := fun i => (e i : Pt d)
  have hcnt : ((supportPairs (gapMatrix p)).card:ℝ) = 2 * deficit d n := by
    rw [gap_count e,he,deficit,pairMaximum_eq hd]
  rw [← hcnt] at hm ⊢
  exact two_moments p hn (gap_nonneg hs e) ht ht' hm

end Contact.Sparse
