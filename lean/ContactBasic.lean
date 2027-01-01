import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Congruent ball packings and contacts

The contact count uses both orientations internally and divides by two.
-/

noncomputable section
namespace Contact
open Finset
open scoped Classical

abbrev Pt (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}

def Sep (s : Finset (Pt d)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ dist x y

def bond (x y : Pt d) : ℝ := if dist x y = 1 then 1 else 0

def degree (s : Finset (Pt d)) (x : Pt d) : ℝ := ∑ y ∈ s, bond x y

def contacts (s : Finset (Pt d)) : ℝ := (∑ x ∈ s, degree s x) / 2

def patch (s : Finset (Pt d)) (z : Pt d) (R : ℝ) : Finset (Pt d) :=
  s.filter fun x => dist x z < R

def density (s : Finset (Pt d)) : ℝ := contacts s / (s.card : ℝ)

theorem Sep.mono {s t : Finset (Pt d)} (hs : Sep s) (h : t ⊆ s) : Sep t :=
  fun x hx y hy => hs x (h hx) y (h hy)

theorem bond_nonneg (x y : Pt d) : 0 ≤ bond x y := by
  unfold bond
  split <;> norm_num

theorem bond_symm (x y : Pt d) : bond x y = bond y x := by
  unfold bond
  rw [dist_comm]

@[simp] theorem bond_self (x : Pt d) : bond x x = 0 := by
  simp [bond]

theorem degree_nonneg (s : Finset (Pt d)) (x : Pt d) : 0 ≤ degree s x :=
  sum_nonneg fun y _ => bond_nonneg x y

theorem contacts_nonneg (s : Finset (Pt d)) : 0 ≤ contacts s :=
  div_nonneg (sum_nonneg fun x _ => degree_nonneg s x) (by norm_num)

theorem density_nonneg (s : Finset (Pt d)) : 0 ≤ density s :=
  div_nonneg (contacts_nonneg s) (Nat.cast_nonneg _)

@[simp] theorem contacts_empty : contacts (∅ : Finset (Pt d)) = 0 := by
  simp [contacts]

@[simp] theorem contacts_singleton (x : Pt d) : contacts {x} = 0 := by
  simp [contacts, degree]

theorem patch_subset (s : Finset (Pt d)) (z : Pt d) (R : ℝ) : patch s z R ⊆ s :=
  filter_subset _ _

end Contact
