import ContactBulk
import Mathlib.Data.Finset.Sym

/-!
# Comparison with the unordered-pair convention of Formal Conjectures

The three definitions below are adapted to standalone notation from
FormalConjecturesForMathlib/Geometry/Metric.lean,
FormalConjecturesForMathlib/Topology/MetricSpace/MetricSeparated.lean and
FormalConjectures/ErdosProblems/1084.lean.
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
See APACHE-2.0.txt in the distribution for the full terms.
The present file neither imports nor assumes any proposed theorem.
-/

noncomputable section
namespace Contact
open Finset
open scoped Classical ENNReal
variable {d n : ℕ}

def unitPairs (s : Finset (Pt d)) : ℕ :=
  (s.sym2.filter fun p => dist p.out.1 p.out.2 = 1).card

def separated (s : Set (Pt d)) : Prop := s.Pairwise (1 ≤ edist · ·)

def pairMaximum (d n : ℕ) : ℕ :=
  ⨆ (s : Finset (Pt d)) (_ : s.card = n) (_ : separated (↑s : Set (Pt d))), unitPairs s

theorem separated_iff (s : Finset (Pt d)) : separated (↑s : Set (Pt d)) ↔ Sep s := by
  have h (x y : Pt d) : 1 ≤ edist x y ↔ 1 ≤ dist x y := by
    rw [edist_dist, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff dist_nonneg]
  exact ⟨fun hs x hx y hy hxy => (h x y).mp (hs hx hy hxy),
    fun hs _ hx _ hy hxy => (h _ _).mpr (hs _ hx _ hy hxy)⟩

private def ordered (s : Finset (Pt d)) :=
  (s ×ˢ s).filter fun p => dist p.1 p.2 = 1

private def forgetOrder (p : Pt d × Pt d) : Sym2 (Pt d) := s(p.1,p.2)

private theorem out_pair (p : Sym2 (Pt d)) : forgetOrder p.out = p := Quot.out_eq p

private theorem out_dist (x y : Pt d) : dist s(x,y).out.1 s(x,y).out.2 = dist x y := by
  rcases Sym2.eq_iff.mp (show s(s(x,y).out.1, s(x,y).out.2) = s(x,y)
      from out_pair _) with h|h
  · rw [h.1,h.2]
  · rw [h.1,h.2,dist_comm]

private theorem card_ordered (s : Finset (Pt d)) : (ordered s).card = arcs s := by
  simp only [ordered,arcs,card_filter,sum_product]

private theorem fiber (s : Finset (Pt d)) (p : Sym2 (Pt d))
    (hp : p ∈ s.sym2) (hu : dist p.out.1 p.out.2 = 1) :
    ((ordered s).filter fun z => forgetOrder z = p).card = 2 := by
  have hm := mem_sym2_iff.mp hp
  have h₁ := hm p.out.1 p.out_fst_mem
  have h₂ := hm p.out.2 p.out_snd_mem
  have hne : p.out.1 ≠ p.out.2 := by
    intro h
    rw [h,dist_self] at hu
    norm_num at hu
  have hn : p.out ≠ p.out.swap := fun h => hne (congrArg Prod.fst h)
  have he : ((ordered s).filter fun z => forgetOrder z = p) = {p.out,p.out.swap} := by
    ext z
    simp only [mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨_,hz⟩
      exact Sym2.mk_eq_mk_iff.mp (hz.trans (out_pair p).symm)
    rintro (rfl|rfl)
    · exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩,hu⟩,out_pair _⟩
    · exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h₂,h₁⟩,(dist_comm _ _).trans hu⟩,
        (Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)).trans (out_pair _)⟩
  rw [he,card_insert_of_notMem (by simpa using hn),card_singleton]

theorem arcs_eq_twice (s : Finset (Pt d)) : arcs s = 2 * unitPairs s := by
  let t := s.sym2.filter fun p => dist p.out.1 p.out.2 = 1
  have h : Set.MapsTo (@forgetOrder d) ↑(ordered s) (t : Set (Sym2 (Pt d))) := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hxy,hp'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mk_mem_sym2_iff.mpr (mem_product.mp hxy),
      (out_dist x y).trans hp'⟩
  rw [← card_ordered,card_eq_sum_card_fiberwise h]
  calc
    _ = ∑ _p ∈ t, 2 := sum_congr rfl fun p hp =>
      fiber s p (mem_filter.mp hp).1 (mem_filter.mp hp).2
    _ = 2 * unitPairs s := by simp [t,unitPairs,mul_comm]

theorem contacts_eq_pairs (s : Finset (Pt d)) : contacts s = (unitPairs s : ℝ) := by
  rw [contacts_eq,arcs_eq_twice]
  push_cast
  ring


private theorem bounded_sup {ι : Sort*} {g : ι → ℕ} {m : ℕ} (h : ∀ i, g i ≤ m) (i : ι) :
    g i ≤ ⨆ j, g j :=
  le_ciSup (show BddAbove (Set.range g) from ⟨m,by rintro _ ⟨a,rfl⟩; exact h a⟩) i

theorem pairMaximum_eq (hd : 0 < d) (n : ℕ) : (pairMaximum d n : ℝ) = f d n := by
  obtain ⟨t,ht,htn,he⟩ := attained hd n
  rw [← he, contacts_eq_pairs]
  have htop (s : Finset (Pt d)) (hc : s.card = n) (hs : separated (↑s : Set (Pt d))) :
      unitPairs s ≤ unitPairs t := by
    have hf := le_f ((separated_iff s).mp hs)
    rw [hc,← he,contacts_eq_pairs,contacts_eq_pairs] at hf
    exact_mod_cast hf
  have hle : pairMaximum d n ≤ unitPairs t :=
    ciSup_le' fun s => ciSup_le' fun hc => ciSup_le' (htop s hc)
  have hge : unitPairs t ≤ pairMaximum d n := by
    unfold pairMaximum
    refine le_trans ?_ (bounded_sup (m := unitPairs t) ?_ t)
    · refine le_trans ?_ (bounded_sup (m := unitPairs t) ?_ htn)
      · exact bounded_sup (htop t htn) ((separated_iff t).mpr ht)
      · exact fun hc => ciSup_le' (htop t hc)
    · exact fun s => ciSup_le' fun hc => ciSup_le' (htop s hc)
  rw [le_antisymm hle hge]

end Contact
