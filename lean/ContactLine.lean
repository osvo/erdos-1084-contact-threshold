import ContactUpper
import ContactPairs

/-!
# The one-dimensional endpoint
-/

noncomputable section
namespace Contact
open Finset
open scoped Classical

private def onLine (r : ℝ) : Pt 1 := EuclideanSpace.single 0 r

private theorem line_coord (r : ℝ) : (onLine r) 0 = r := by
  simp [onLine]

private theorem line_ext {x y : Pt 1} (h : x 0 = y 0) : x = y := by
  apply PiLp.ext
  intro i
  rw [Subsingleton.elim i 0]
  exact h

private theorem line_dist (x y : Pt 1) : dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, Real.dist_eq]

private theorem line_degree (s : Finset (Pt 1)) (x : Pt 1) : degree s x ≤ 2 := by
  have hh : (s.filter fun y => dist x y = 1) ⊆ {onLine (x 0 - 1),onLine (x 0 + 1)} := by
    intro y hy
    have h := (mem_filter.mp hy).2
    rw [line_dist,abs_eq (by norm_num : (0:ℝ) ≤ 1)] at h
    rw [mem_insert, mem_singleton]
    rcases h with h|h
    · exact Or.inl (line_ext (by rw [line_coord]; linarith))
    · exact Or.inr (line_ext (by rw [line_coord]; linarith))
  unfold degree bond
  rw [sum_boole]
  exact_mod_cast (card_le_card hh).trans card_le_two

theorem line_optimum : optimum 1 = 1 := by
  apply le_antisymm
  · refine optimum_le (by norm_num) ?_
    intro s _ hn
    rw [density_le_iff hn, contacts]
    have h := sum_le_sum (s := s) (fun x _ => line_degree s x)
    rw [sum_const,nsmul_eq_mul] at h
    linarith
  have h := strict_upper (d := 1) (n := 1) (by decide) (by decide)
  norm_num at h
  linarith [f_nonneg 1 1]

private theorem augment_line {n : ℕ} (hn : 0 < n) :
    f 1 n + 1 ≤ f 1 (n+1) := by
  obtain ⟨s,hs,hc,he⟩ := attained (by decide : 0 < 1) n
  obtain ⟨x,hx,hmax⟩ := exists_max_image s (fun y => y 0) (card_pos.mp (by omega))
  let z := onLine (x 0 + 1)
  have hz : z 0 = x 0 + 1 := line_coord _
  have h : ∀ y ∈ s, ∀ u ∈ ({z} : Finset (Pt 1)), 1 ≤ dist y u := by
    intro y hy u hu
    rw [mem_singleton.mp hu, dist_comm, line_dist, hz]
    exact le_trans (by linarith [hmax y hy] : (1:ℝ) ≤ x 0 + 1 - y 0) (le_abs_self _)
  have hp := sep_join hs (show Sep ({z} : Finset (Pt 1)) by simp [Sep]) h
  have hf := le_f hp
  have hd := disjoint_sep h
  rw [card_union_of_disjoint hd,card_singleton,hc,join_count hd,he,contacts_singleton,
    add_zero] at hf
  have hb : bond x z = 1 := by
    unfold bond
    rw [line_dist, hz, show x 0 - (x 0+1) = -1 by ring]
    norm_num
  simp only [sum_singleton] at hf
  have hb' := single_le_sum (f := fun y => bond y z) (fun y _ => bond_nonneg y z) hx
  linarith

theorem line (n : ℕ) : pairMaximum 1 n = n - 1 := by
  have he := pairMaximum_eq (by decide : 0 < 1) n
  have hu := strict_upper (d := 1) (n := n) (by decide)
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · rw [f_zero (by decide)] at he
    simpa using he
  specialize hu hn
  rw [line_optimum,min_eq_left (show 1 ≤ n from hn),Nat.cast_one,one_mul] at hu
  have hl : (n:ℝ) - 1 ≤ f 1 n := by
    clear he hu
    induction n, hn using Nat.le_induction with
    | base => simpa using f_nonneg 1 1
    | succ n hn ih => push_cast; linarith [augment_line hn]
  have he' := he.trans (le_antisymm hu hl)
  rw [← Nat.cast_pred hn] at he'
  exact_mod_cast he'

end Contact
