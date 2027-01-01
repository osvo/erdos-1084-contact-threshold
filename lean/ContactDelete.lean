import ContactPairs

/-!
# Preserving the proportion of contacts at every smaller cardinality
-/

noncomputable section
namespace Contact
open Finset
open scoped Classical
variable {d n : ℕ}

theorem erase_degree {s : Finset (Pt d)} {x : Pt d} (hx : x ∈ s) :
    contacts s = contacts (s.erase x) + degree s x := by
  have hd : Disjoint ({x} : Finset (Pt d)) (s.erase x) := by simp
  have h := join_count hd
  rw [singleton_union,insert_erase hx,contacts_singleton,zero_add,sum_singleton] at h
  have he := add_sum_erase s (bond x) hx
  rw [bond_self,zero_add] at he
  rwa [he] at h

theorem average_degree {s : Finset (Pt d)} (hn : s.Nonempty) :
    ∃ x ∈ s, degree s x * (s.card:ℝ) ≤ 2 * contacts s := by
  obtain ⟨x,hx,hmin⟩ := exists_min_image s (degree s) hn
  have h := sum_le_sum (s := s) (fun y hy => hmin y hy)
  rw [sum_const,nsmul_eq_mul] at h
  exact ⟨x,hx,by unfold contacts; linarith⟩

theorem keep_fraction (hd : 0 < d) (p : ℝ) (s : Finset (Pt d)) (hs : Sep s)
    (hn : n ≤ s.card) (hc : p * (s.card.choose 2 : ℝ) ≤ contacts s) :
    p * (n.choose 2 : ℝ) ≤ (pairMaximum d n : ℝ) := by
  rw [pairMaximum_eq hd]
  by_cases hsmall : n ≤ 1
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < 2),Nat.cast_zero,mul_zero]
    exact f_nonneg _ _
  suffices h : ∀ j : ℕ, ∀ t : Finset (Pt d), t.card = n+j → Sep t →
      p * (t.card.choose 2 : ℝ) ≤ contacts t →
      p * (n.choose 2 : ℝ) ≤ f d n from h (s.card-n) s (by omega) hs hc
  intro j
  induction j with
  | zero =>
    intro t he ht hf
    have hu := hf.trans (le_f ht)
    simpa [he] using hu
  | succ j ih =>
    intro t he ht hf
    have hne : t.Nonempty := card_pos.mp (by omega)
    obtain ⟨x,hx,hx'⟩ := average_degree hne
    refine ih (t.erase x) (by rw [card_erase_of_mem hx]; omega)
      (ht.mono (erase_subset x t)) ?_
    have hct : (2:ℝ) ≤ t.card := by exact_mod_cast (show 2 ≤ t.card by omega)
    have hpos : 0 < (t.card:ℝ) := by linarith
    rw [Nat.cast_choose_two,card_erase_of_mem hx,Nat.cast_pred (card_pos.mpr hne)]
    rw [Nat.cast_choose_two] at hf
    have hmul := mul_le_mul_of_nonneg_right hf (show (0:ℝ) ≤ (t.card:ℝ)-2 by linarith)
    apply (mul_le_mul_iff_of_pos_right hpos).mp
    nlinarith only [hmul,hx',congrArg (fun a : ℝ => a * t.card) (erase_degree hx)]

end Contact
