import ContactFinite
import ContactWindow

/-!
# The least linear coefficient and a bounded-radius test
-/

noncomputable section
namespace Contact
open Finset
open scoped Classical
variable {d : ℕ}

def ratios (d : ℕ) : Set ℝ :=
  {a | ∃ s : Finset (Pt d), Sep s ∧ density s = a}

def optimum (d : ℕ) : ℝ := sSup (ratios d)

theorem degree_bound {s : Finset (Pt d)} (hs : Sep s) (x : Pt d) :
    degree s x ≤ (3 : ℝ)^d := by
  unfold degree bond
  rw [sum_boole]
  have hb := ball_card (s.filter fun y => dist x y = 1)
    (hs.mono (filter_subset _ _)) x 1 (by norm_num) (by
      intro y hy
      rw [dist_comm, (mem_filter.mp hy).2])
  norm_num at hb
  exact hb

theorem density_mul (s : Finset (Pt d)) : density s * s.card = contacts s := by
  by_cases h : s = ∅
  · simp [h]
  have hp : (s.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h)
  exact div_mul_cancel₀ _ hp

theorem density_le_iff {s : Finset (Pt d)} {w : ℝ} (hne : s.Nonempty) :
    density s ≤ w ↔ contacts s ≤ w * s.card := by
  have hp : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hne
  exact div_le_iff₀ hp

theorem density_bound {s : Finset (Pt d)} (hs : Sep s) : density s ≤ (3 : ℝ)^d/2 := by
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h, density]
    positivity
  rw [density_le_iff h, contacts]
  have hsum := sum_le_sum (s := s) (fun x _ => degree_bound hs x)
  rw [sum_const, nsmul_eq_mul] at hsum
  linarith

theorem sep_empty (d : ℕ) : Sep (∅ : Finset (Pt d)) := by simp [Sep]

theorem zero_mem (d : ℕ) : 0 ∈ ratios d :=
  ⟨∅,sep_empty d,by simp [density]⟩

theorem ratios_bdd (d : ℕ) : BddAbove (ratios d) := by
  refine ⟨(3 : ℝ)^d/2, ?_⟩
  rintro a ⟨s, hs, rfl⟩
  exact density_bound hs

theorem optimum_nonneg (d : ℕ) : 0 ≤ optimum d :=
  le_csSup (ratios_bdd d) (zero_mem d)

theorem density_le {s : Finset (Pt d)} (hs : Sep s) : density s ≤ optimum d :=
  le_csSup (ratios_bdd d) ⟨s,hs,rfl⟩

theorem optimum_le {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ s : Finset (Pt d), Sep s → s.Nonempty → density s ≤ A) :
    optimum d ≤ A := by
  refine csSup_le ⟨0,zero_mem d⟩ ?_
  rintro x ⟨s,hs,rfl⟩
  rcases s.eq_empty_or_nonempty with he|hne
  · simpa [he,density] using ha
  exact h s hs hne

theorem scale_optimum {c A : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ A)
    (h : ∀ s : Finset (Pt d), Sep s → s.Nonempty → c * density s ≤ A) :
    c * optimum d ≤ A := by
  rcases hc.eq_or_lt with he|hp
  · simpa [← he] using ha
  apply (le_div_iff₀' hp).mp
  exact optimum_le (div_nonneg ha hp.le) fun s hs hn => (le_div_iff₀' hp).mpr (h s hs hn)

theorem f_le (hd : 0 < d) (n : ℕ) : f d n ≤ optimum d * n := by
  obtain ⟨s, hs, hc, he⟩ := attained hd n
  rw [← he, ← hc, ← density_mul]
  exact mul_le_mul_of_nonneg_right (density_le hs) (Nat.cast_nonneg _)

theorem optimum_best (hd : 0 < d) {a : ℝ} :
    optimum d ≤ a ↔ ∀ n : ℕ, f d n ≤ a * n := by
  constructor
  · exact fun h n => (f_le hd n).trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n))
  intro h
  apply optimum_le
  · simpa using (f_nonneg d 1).trans (h 1)
  intro s hs hn
  exact (density_le_iff hn).mpr ((le_f hs).trans (h _))

theorem optimum_pos (hd : 0 < d) : 0 < optimum d := by
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨x,hx⟩ := exists_norm_eq (Pt d) (show (0:ℝ) ≤ 1 by norm_num)
  have hne : x ≠ 0 := by intro h; simp [h] at hx
  have h' : dist x 0 = 1 := by simpa using hx
  have hs : Sep ({x,0} : Finset (Pt d)) := by
    intro u hu v hv huv
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · contradiction
    · exact h'.ge
    · rw [dist_comm]; exact h'.ge
    · contradiction
  apply lt_of_lt_of_le _ (density_le hs)
  have h0 : x ∉ ({0} : Finset (Pt d)) := by simpa using hne
  have h1 : bond x 0 = 1 := by simp [bond, h']
  simp only [density, contacts, degree, sum_insert h0, sum_singleton, bond_self,
    bond_symm 0 x, h1, card_insert_of_notMem h0, card_singleton]
  norm_num

end Contact
