import ContactGaps
import ContactSpectral
import ContactOvoid

/-!
# Finite two-sided estimates for the minimum number of noncontacts
-/

noncomputable section
namespace Contact
open Finset
open scoped Classical

def deficit (d n : ℕ) : ℝ := (n.choose 2 : ℝ) - (pairMaximum d n : ℝ)

theorem deficit_lower {d n k : ℕ} (hd : 0 < d) (hk : 2*(d+1) < k) (hkn : k ≤ n)
    {z : ℝ} (hz : 0 ≤ z)
    (hc : (d+1:ℝ)*k*((k:ℝ)-(d+1)) ≤ z^3 * ((k:ℝ)-2*(d+1))^2) :
    ((n:ℝ)-k+1)^2 ≤ 2 * deficit d n * (1+z) := by
  obtain ⟨s,hs,hcard,he⟩ := attained hd n
  let e : Fin n ≃ s := (equivFinOfCardEq hcard).symm
  let p : Fin n → Pt d := fun i => (e i : Pt d)
  have hspec : SpectralData (gapMatrix p) k (d+1) :=
    contact_spectrum (k := k) p _ (fun _ _ => rfl)
  have hm := matrix_support (gap_nonneg hs e) (gap_symm p) hspec (by omega) hk hkn hz
    (by push_cast; exact hc)
  rw [gap_count e, he] at hm
  rw [deficit,pairMaximum_eq hd]
  exact hm

theorem deficit_upper {q d n : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hd : (q-1)*(q^2+1) ≤ d) (hn : n ≤ q^4) :
    deficit d n ≤ (n.choose 2 : ℝ) / (q+1) := by
  have h := Ovoid.prime_bound hq hq2 hd hn
  unfold deficit
  have he : (n.choose 2 : ℝ) / (q+1) =
      (n.choose 2 : ℝ) - (q:ℝ)/(q+1) * (n.choose 2 : ℝ) := by
    field_simp
    ring
  rw [he]
  exact sub_le_sub_left h _

end Contact
