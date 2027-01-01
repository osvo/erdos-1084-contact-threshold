import ContactWords

/-!
# The two nonzero weights and their multiplicities
-/

noncomputable section
namespace Contact.Ovoid
open Finset
open scoped Classical
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {t : F}

def zeroCount (t : F) (w : Msg F) : ℕ :=
  (univ.filter fun z => value t w z = 0).card

def weight (t : F) (w : Msg F) : ℕ :=
  (univ.filter fun z => value t w z ≠ 0).card

theorem count_roots (a u v b : F) : zeroCount t (a,u,v,b) =
    (if a = 0 then 1 else 0) + (roots t a u v b).card := by
  unfold zeroCount roots
  rw [card_filter, Fintype.sum_option,card_filter]
  rfl

theorem msg_reduction (hF : ringChar F ≠ 2) (h2 : (2:F) ≠ 0)
    (ht : quadraticChar F t = -1) (w : Msg F) (h : w ≠ 0) :
    zeroCount t w = if rare t w then 1 else Fintype.card F + 1 := by
  rcases w with ⟨a,u,v,b⟩
  rw [count_roots]
  by_cases ha : a = 0
  · subst a
    by_cases huv : u = 0 ∧ v = 0
    · obtain ⟨rfl,rfl⟩ := huv
      have hb : b ≠ 0 := by intro hb; subst b; exact h rfl
      simp [rare,roots,evalAt,hb]
    push Not at huv
    have hor : u ≠ 0 ∨ v ≠ 0 := or_iff_not_imp_left.mpr (fun hu => huv (not_not.mp hu))
    have hrare : ¬rare t (0,u,v,b) := by
      simp only [rare,if_true]
      exact fun H => huv H.1 H.2.1
    rw [if_neg hrare,affine_card t b hor,if_pos rfl,Nat.add_comm]
  have he := quad_card h2 (not_zero ht) ha u v b
  rw [if_neg ha,zero_add,he]
  by_cases hb : b = exceptional t a u v
  · subst b
    rw [sub_self,zero_div,zero_level ht,if_pos]
    simp [rare,ha]
  rw [nonsplit_level hF h2 ht (div_ne_zero (sub_ne_zero.mpr (Ne.symm hb)) ha),if_neg]
  simp [rare,ha,hb]

theorem weight_add_zero (t : F) (w : Msg F) :
    weight t w + zeroCount t w = (Fintype.card F)^2 + 1 := by
  have h := card_filter_add_card_filter_not (s := univ) (fun z => value t w z = 0)
  unfold weight zeroCount
  rw [add_comm,h,card_univ,Fintype.card_option,Fintype.card_prod,sq]

theorem two_weights (hF : ringChar F ≠ 2) (h2 : (2:F) ≠ 0)
    (ht : quadraticChar F t = -1) (w : Msg F) (h : w ≠ 0) :
    weight t w = if rare t w then (Fintype.card F)^2
      else (Fintype.card F)^2 - Fintype.card F := by
  have he := weight_add_zero t w
  rw [msg_reduction hF h2 ht w h] at he
  by_cases hr : rare t w <;> simp only [hr,if_true,if_false] at he ⊢ <;> omega

omit [Fintype F] in
theorem rare_zero (t : F) : ¬ rare t (0 : Msg F) := by
  change ¬ rare t (0,0,0,0)
  simp [rare]

theorem rare_card (t : F) :
    (univ.filter fun w => rare t w).card = (Fintype.card F - 1) * ((Fintype.card F)^2 + 1) := by
  have h0 : (∑ b : F, if b ≠ 0 then 1 else 0) = Fintype.card F - 1 := by
    rw [sum_boole,show (univ.filter fun b : F => b ≠ 0) = univ.erase 0 by ext; simp,
      card_erase_of_mem (mem_univ _),card_univ,Nat.cast_id]
  have h1 (a : F) : (∑ u : F, ∑ v : F, ∑ b : F, if rare t (a,u,v,b) then 1 else 0) =
      if a = 0 then Fintype.card F - 1 else (Fintype.card F)^2 := by
    by_cases ha : a = 0
    · subst a
      simp [rare,ite_and,sum_ite_irrel]
      simpa using h0
    simp [rare,ha,sq]
  rw [card_filter]
  simp only [Msg,Fintype.sum_prod_type, h1]
  have he (a : F) : (if a = 0 then Fintype.card F - 1 else Fintype.card F^2) =
      (if a = 0 then Fintype.card F - 1 else 0) +
      (if a ≠ 0 then 1 else 0) * Fintype.card F^2 := by
    by_cases ha : a = 0 <;> simp [ha]
  simp only [he,sum_add_distrib,←sum_mul,h0]
  simp
  ring

end Contact.Ovoid
