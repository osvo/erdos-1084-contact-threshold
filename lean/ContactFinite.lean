import ContactBasic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Attaining the finite extremum and taking disjoint unions
-/
noncomputable section
namespace Contact
open Finset
open scoped Classical
variable {d : ℕ}

def arcs (s : Finset (Pt d)) : ℕ :=
  ∑ x ∈ s, (s.filter fun y => dist x y = 1).card

theorem contacts_eq (s : Finset (Pt d)) : contacts s = (arcs s : ℝ) / 2 := by
  unfold contacts degree bond arcs
  simp only [sum_boole, Nat.cast_sum]

theorem arcs_le (s : Finset (Pt d)) : arcs s ≤ s.card * s.card := by
  exact (sum_le_sum (s := s) (fun x _ =>
    card_filter_le s (fun y => dist x y = 1))).trans (by simp)

def scores (d n : ℕ) : Set ℕ :=
  {a | ∃ s : Finset (Pt d), Sep s ∧ s.card = n ∧ arcs s = a}

def f (d n : ℕ) : ℝ := (sSup (scores d n) : ℕ) / (2 : ℝ)

theorem scores_bdd (d n : ℕ) : BddAbove (scores d n) := by
  refine ⟨n*n, ?_⟩
  rintro a ⟨s, _, rfl, rfl⟩
  exact arcs_le s

theorem le_f {s : Finset (Pt d)} (hs : Sep s) : contacts s ≤ f d s.card := by
  rw [contacts_eq, f]
  have h := le_csSup (scores_bdd d s.card)
    (show arcs s ∈ scores d s.card from ⟨s,hs,rfl,rfl⟩)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem sep_join {s t : Finset (Pt d)} (hs : Sep s) (ht : Sep t)
    (h : ∀ x ∈ s, ∀ y ∈ t, 1 ≤ dist x y) : Sep (s ∪ t) := by
  intro x hx y hy hne
  rcases mem_union.mp hx with a | a <;> rcases mem_union.mp hy with b | b
  · exact hs x a y b hne
  · exact h x a y b
  · rw [dist_comm]
    exact h y b x a
  · exact ht x a y b hne

theorem disjoint_sep {s t : Finset (Pt d)}
    (h : ∀ x ∈ s, ∀ y ∈ t, 1 ≤ dist x y) : Disjoint s t := by
  apply disjoint_left.mpr
  intro x hx hy
  have := h x hx x hy
  norm_num at this

theorem join_count {s t : Finset (Pt d)} (h : Disjoint s t) :
    contacts (s ∪ t) =
    contacts s + contacts t + ∑ x ∈ s, ∑ y ∈ t, bond x y := by
  simp only [contacts, degree, sum_union h, sum_add_distrib]
  have hsw : (∑ x ∈ t, ∑ y ∈ s, bond x y) =
      ∑ y ∈ s, ∑ x ∈ t, bond y x := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => bond_symm _ _
  rw [hsw]
  ring

def move (s : Finset (Pt d)) (a : Pt d) := s.image fun x => x + a

theorem shift_inj (a : Pt d) : Function.Injective (fun x : Pt d => x + a) :=
  fun _ _ h => add_right_cancel h

@[simp] theorem card_move (s : Finset (Pt d)) (a : Pt d) : (move s a).card = s.card :=
  card_image_of_injective s (shift_inj a)

theorem sep_move {s : Finset (Pt d)} (hs : Sep s) (a : Pt d) : Sep (move s a) := by
  intro x hx y hy hxy
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
  rw [dist_add_right]
  exact hs u hu v hv (fun h => hxy (congrArg (· + a) h))

@[simp] theorem contacts_move (s : Finset (Pt d)) (a : Pt d) :
    contacts (move s a) = contacts s := by
  unfold contacts degree move
  rw [sum_image (shift_inj a).injOn]
  refine congrArg (· / (2 : ℝ)) (sum_congr rfl ?_)
  intro x _
  rw [sum_image (shift_inj a).injOn]
  simp only [bond, dist_add_right]

theorem far_shift (hd : 0 < d) (s t : Finset (Pt d)) :
    ∃ a : Pt d, ∀ x ∈ move s a, ∀ y ∈ t, 1 ≤ dist x y := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨R, hR⟩ := (s ∪ t).finite_toSet.isBounded.subset_ball (0 : Pt d)
  obtain ⟨a, ha⟩ := NormedSpace.exists_lt_norm ℝ (Pt d) (R+R+1)
  refine ⟨a, ?_⟩
  intro z hz y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  have hx' := Metric.mem_ball.mp (hR (show x ∈ (↑(s ∪ t) : Set (Pt d)) from mem_union_left _ hx))
  have hy' := Metric.mem_ball.mp (hR (show y ∈ (↑(s ∪ t) : Set (Pt d)) from mem_union_right _ hy))
  have ha' : dist (x+a) x = ‖a‖ := by rw [dist_eq_norm]; simp
  linarith [dist_triangle (x+a) y x, dist_triangle y 0 x, dist_comm 0 x]

theorem pack_join {s t : Finset (Pt d)} (hs : Sep s) (ht : Sep t) (a : Pt d)
    (h : ∀ x ∈ move s a, ∀ y ∈ t, 1 ≤ dist x y) :
    Sep (move s a ∪ t) ∧ (move s a ∪ t).card = s.card + t.card ∧
    contacts (move s a ∪ t) =
      contacts s + contacts t + ∑ x ∈ s, ∑ y ∈ t, bond (x+a) y := by
  refine ⟨sep_join (sep_move hs a) ht h, ?_, ?_⟩
  · rw [card_union_of_disjoint (disjoint_sep h), card_move]
  · rw [join_count (disjoint_sep h), contacts_move]
    unfold move
    rw [sum_image (shift_inj a).injOn]

theorem packing_exists (hd : 0 < d) (n : ℕ) :
    ∃ s : Finset (Pt d), Sep s ∧ s.card = n := by
  induction n with
  | zero => exact ⟨∅, by simp [Sep], rfl⟩
  | succ n ih =>
    obtain ⟨s,hs,hc⟩ := ih
    obtain ⟨a,ha⟩ := far_shift hd s {0}
    obtain ⟨hp, hm, _⟩ := pack_join hs (show Sep ({0} : Finset (Pt d)) by simp [Sep]) a ha
    exact ⟨_,hp,by simpa [hc] using hm⟩

theorem attained (hd : 0 < d) (n : ℕ) :
    ∃ s : Finset (Pt d), Sep s ∧ s.card = n ∧ contacts s = f d n := by
  obtain ⟨s,hs,hn⟩ := packing_exists hd n
  have h : (scores d n).Nonempty := ⟨arcs s,s,hs,hn,rfl⟩
  obtain ⟨t,ht,hc,htop⟩ := Nat.sSup_mem h (scores_bdd d n)
  exact ⟨t,ht,hc,by rw [contacts_eq,htop,f]⟩

theorem f_nonneg (d n : ℕ) : 0 ≤ f d n := by
  unfold f
  positivity

theorem f_zero (hd : 0 < d) : f d 0 = 0 := by
  obtain ⟨s,_,hc,he⟩ := attained hd 0
  rw [← he, card_eq_zero.mp hc, contacts_empty]

theorem f_add (hd : 0 < d) (m n : ℕ) : f d m + f d n ≤ f d (m+n) := by
  obtain ⟨s,hs,hc,he⟩ := attained hd m
  obtain ⟨t,ht,hd',he'⟩ := attained hd n
  obtain ⟨a,ha⟩ := far_shift hd s t
  obtain ⟨hu, hcard, hcount⟩ := pack_join hs ht a ha
  have h := le_f hu
  rw [hcard,hc,hd',hcount,he,he'] at h
  exact (le_add_of_nonneg_right (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => bond_nonneg _ _)).trans h

end Contact
