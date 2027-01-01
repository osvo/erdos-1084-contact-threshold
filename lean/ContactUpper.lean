import ContactBulk
import ContactTranslate

/-!
# A strict upper bound relative to the optimal coefficient
-/

noncomputable section
namespace Contact
open Finset
open scoped Classical
variable {d n : ℕ}

theorem doubling (hd : 0 < d) (hn : 0 < n) :
    2 * f d n + (min d n : ℕ) ≤ f d (n+n) := by
  obtain ⟨s,hs,hc,he⟩ := attained hd n
  obtain ⟨t,hsep,hbridge⟩ := translation_bridge hd s (card_pos.mp (by omega))
  have h : ∀ x ∈ move s t, ∀ y ∈ s, 1 ≤ dist x y := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact hsep u hu
  obtain ⟨hp,hcard,hjoin⟩ := pack_join hs hs t h
  have hmax := le_f hp
  rw [hcard,hc,hjoin,he] at hmax
  rw [hc] at hbridge
  linarith

private def excess (d n : ℕ) : ℝ := f d n + (min d n : ℕ) - optimum d * n

private theorem grow (hd : 0 < d) (hn : 0 < n) :
    2 * excess d n ≤ excess d (n+n) := by
  have hm : min (d:ℝ) (n:ℝ) ≤ min (d : ℝ) (↑(n+n) : ℝ) :=
    min_le_min le_rfl (by exact_mod_cast Nat.le_add_right n n)
  have h := doubling hd hn
  unfold excess
  push_cast at h hm ⊢
  linarith

private theorem amplify (hd : 0 < d) (hn : 0 < n) (k : ℕ) :
    ∃ m : ℕ, 0 < m ∧ (2:ℝ)^k * excess d n ≤ excess d m := by
  induction k with
  | zero => exact ⟨n,hn,by simp⟩
  | succ k ih =>
    obtain ⟨m,hm,he⟩ := ih
    refine ⟨m+m, by omega, ?_⟩
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left he (by norm_num)).trans (grow hd hm)

theorem strict_upper (hd : 0 < d) (hn : 0 < n) :
    f d n ≤ optimum d * n - (min d n : ℕ) := by
  by_contra! h
  have he : 0 < excess d n := by unfold excess; linarith
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((d:ℝ) / excess d n) (by norm_num : (1:ℝ) < 2)
  obtain ⟨m,_,hm⟩ := amplify hd hn k
  have hm' : (d:ℝ) < excess d m := ((div_lt_iff₀ he).mp hk).trans_le hm
  have hb : ((min d m : ℕ):ℝ) ≤ d := by exact_mod_cast Nat.min_le_left d m
  unfold excess at hm'
  linarith [f_le hd m]

end Contact
