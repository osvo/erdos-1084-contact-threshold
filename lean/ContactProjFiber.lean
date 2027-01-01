import ContactOvoid
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Norm.Defs
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Fibres of projections of the norm code
-/

noncomputable section
namespace Contact.Projected
open Finset
open scoped Classical

theorem constant_fibre {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] (f : X →+ Y) (hf : Function.Surjective f)
    (b : ℕ) (hb : Fintype.card X = Fintype.card Y * b) (u : Y) :
    (univ.filter fun x => f x = u).card = b := by
  let n := (univ.filter fun x => f x = u).card
  have he (v : Y) : (univ.filter fun x => f x = v).card = n := by
    obtain ⟨a,ha⟩ := hf (u-v)
    refine card_bij (fun x _ => a + x) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter,mem_univ,true_and] at hx ⊢
      rw [map_add,ha,hx,sub_add_cancel]
    · intro x _ y _ h
      exact add_left_cancel h
    · intro x hx
      refine ⟨x-a,?_,by abel⟩
      simp only [mem_filter,mem_univ,true_and] at hx ⊢
      rw [map_sub,ha,hx]
      abel
  have h := sum_card_fiberwise_eq_card_filter univ univ f
  rw [show (∑ j, (univ.filter fun x => f x = j).card) =
    Fintype.card Y * n by simp only [he,sum_const,smul_eq_mul,card_univ]] at h
  simp only [mem_univ,filter_true,card_univ,hb] at h
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos h

variable {F E K : Type} [Field F] [Field E] [Field K]
  [Fintype F] [Fintype E] [Fintype K] [Algebra F E]

abbrev Msg (F E K : Type) [Field F] [Field E] [Algebra F E] :=
  F × (E →ₗ[F] F) × K

def entry (π : F →+ K) (w : Msg F E K) (z : E) : K :=
  π (w.1 * Algebra.norm F z + w.2.1 z) + w.2.2

omit [Fintype F] [Fintype E] [Fintype K] in
theorem entry_sub (π : F →+ K) (w v : Msg F E K) (z : E) :
    entry π (w-v) z = entry π w z - entry π v z := by
  simp only [entry,Prod.fst_sub,Prod.snd_sub,LinearMap.sub_apply,sub_mul,map_add,map_sub]
  abel

def zeros (π : F →+ K) (w : Msg F E K) : ℕ :=
  (univ.filter fun z => entry π w z = 0).card

omit [Fintype K] in
theorem zeros_unfold (π : F →+ K) (w : Msg F E K) :
    zeros π w =
    ∑ t ∈ univ.filter (fun t => π t = -w.2.2),
    (univ.filter fun z => w.1 * Algebra.norm F z + w.2.1 z = t).card := by
  unfold zeros
  rw [sum_card_fiberwise_eq_card_filter univ _ (fun z => w.1 * Algebra.norm F z + w.2.1 z)]
  simp only [mem_filter,mem_univ,true_and,entry,add_eq_zero_iff_eq_neg]

theorem zeros_linear (hE : Module.finrank F E = 2)
    (π : F →+ K) (hπ : Function.Surjective π) {b : ℕ}
    (hb : Fintype.card F = Fintype.card K * b)
    {l : E →ₗ[F] F} (hl : l ≠ 0) (c : K) :
    zeros π ((0:F),l,c) = b * Fintype.card F := by
  have he : Fintype.card E = Fintype.card F * Fintype.card F := by
    rw [Module.card_eq_pow_finrank (K := F),hE,sq]
  have hf (t : F) : (univ.filter fun z => l z = t).card = Fintype.card F :=
    constant_fibre l.toAddMonoidHom (LinearMap.surjective_of_ne_zero hl) _ he t
  rw [zeros_unfold]
  simp only [zero_mul,zero_add,hf,sum_const,smul_eq_mul,constant_fibre π hπ b hb]

def NormFibres (F E : Type) [Field F] [Field E] [Fintype F] [Fintype E]
    [Algebra F E] : Prop :=
  ∀ a : F, a ≠ 0 → ∀ l : E →ₗ[F] F, ∃ c : F, ∀ t : F,
    (univ.filter fun z => a * Algebra.norm F z + l z = t).card =
    if t = c then 1 else Fintype.card F + 1

theorem zeros_quadratic (hQ : NormFibres F E)
    (π : F →+ K) (hπ : Function.Surjective π) {b : ℕ}
    (hb : Fintype.card F = Fintype.card K * b)
    {a : F} (ha : a ≠ 0) (l : E →ₗ[F] F) :
    ∃ u : K, ∀ c : K, zeros π (a,l,c) + (if c = u then Fintype.card F else 0)
       = b * (Fintype.card F + 1) := by
  obtain ⟨v,hv⟩ := hQ a ha l
  refine ⟨-π v, fun c => ?_⟩
  let U := univ.filter fun t => π t = -c
  let q := Fintype.card F
  have hmem : v ∈ U ↔ c = -π v := by
    simp only [U,mem_filter,mem_univ,true_and]
    constructor <;> intro h <;> rw [h,neg_neg]
  have hc : U.card = b := constant_fibre π hπ b hb _

  have he (t : F) : (if t = v then 1 else q + 1) + (if t = v then q else 0) = q + 1 := by
    split <;> omega
  have hs := sum_congr (s₁ := U) (s₂ := U) rfl (fun t _ => he t)
  rw [sum_add_distrib,sum_ite_eq',if_congr hmem rfl rfl,sum_const,hc,smul_eq_mul] at hs
  rw [zeros_unfold]
  simp only [hv]
  exact hs

end Contact.Projected
