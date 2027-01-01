import ContactEmbed
import ContactDelete

/-!
# Finite uniform contact bounds from the classical ovoid code
-/

noncomputable section
namespace Contact.Ovoid
open Finset
open scoped Classical
variable {d n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F] {t : F}

theorem realized_injective (e : Axis F ↪ Fin d) (hF : ringChar F ≠ 2) (h2 : (2:F) ≠ 0)
    (ht : quadraticChar F t = -1) : Function.Injective (realize e t) := by
  intro w v he
  by_contra h
  have hu := (geometry e hF h2 ht h).1
  rw [he,dist_self] at hu
  norm_num at hu

def points (e : Axis F ↪ Fin d) (t : F) := univ.image (realize e t)

theorem points_card (e : Axis F ↪ Fin d) (hF : ringChar F ≠ 2) (h2 : (2:F) ≠ 0)
    (ht : quadraticChar F t = -1) : (points e t).card = (Fintype.card F)^4 := by
  unfold points
  rw [card_image_of_injective _ (realized_injective e hF h2 ht),card_univ]
  simp only [Msg,Fintype.card_prod]
  ring

theorem points_sep (e : Axis F ↪ Fin d) (hF : ringChar F ≠ 2) (h2 : (2:F) ≠ 0)
    (ht : quadraticChar F t = -1) : Sep (points e t) := by
  intro x hx y hy hne
  obtain ⟨w,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hy
  exact (geometry e hF h2 ht (show w ≠ v from fun h => hne (congrArg _ h))).1

theorem edge_test (e : Axis F ↪ Fin d) (hF : ringChar F ≠ 2) (h2 : (2:F) ≠ 0)
    (ht : quadraticChar F t = -1) (w v : Msg F) :
    bond (realize e t w) (realize e t v) =
    1 - (if w = v then (1:ℝ) else 0) - (if rare t (w-v) then (1:ℝ) else 0) := by
  by_cases h : w = v
  · simp [h,rare_zero]
  have he := (geometry e hF h2 ht h).2
  by_cases hr : rare t (w-v)
  · simp [h,hr,bond,he]
  · simp [h,hr,bond,he]

theorem point_degree (e : Axis F ↪ Fin d) (hF : ringChar F ≠ 2) (h2 : (2:F) ≠ 0)
    (ht : quadraticChar F t = -1) (w : Msg F) :
    degree (points e t) (realize e t w) =
    (Fintype.card F : ℝ)^4 - 1 - ((Fintype.card F : ℝ)-1)*((Fintype.card F : ℝ)^2+1) := by
  have hcard : Fintype.card (Msg F) = Fintype.card F ^ 4 := by
    simp only [Msg,Fintype.card_prod]
    ring
  have hrare : (∑ v : Msg F, if rare t (w-v) then (1:ℝ) else 0) =
      ((Fintype.card F : ℝ)-1)*((Fintype.card F : ℝ)^2+1) := by
    have he := (Equiv.subLeft w).sum_comp (fun v => if rare t v then (1:ℝ) else 0)
    change (∑ v : Msg F, if rare t (w-v) then (1:ℝ) else 0) = _ at he
    rw [he,sum_boole,rare_card,Nat.cast_mul,Nat.cast_pred Fintype.card_pos]
    push_cast
    rfl
  unfold degree points
  rw [sum_image (realized_injective e hF h2 ht).injOn]
  simp only [edge_test e hF h2 ht, sum_sub_distrib,hrare, sum_ite_eq,mem_univ,if_true]
  rw [sum_const,card_univ,hcard,nsmul_eq_mul,mul_one,Nat.cast_pow]

theorem contacts_exact (e : Axis F ↪ Fin d) (hF : ringChar F ≠ 2) (h2 : (2:F) ≠ 0)
    (ht : quadraticChar F t = -1) :
    contacts (points e t) =
      (Fintype.card F : ℝ)/(Fintype.card F+1) * ((points e t).card.choose 2 : ℝ) := by
  have hdeg (x : Pt d) (hx : x ∈ points e t) :
      degree (points e t) x =
      (Fintype.card F : ℝ)^4 - 1 - ((Fintype.card F : ℝ)-1)*((Fintype.card F : ℝ)^2+1) := by
    obtain ⟨w,_,rfl⟩ := mem_image.mp hx
    exact point_degree e hF h2 ht w
  unfold contacts
  rw [sum_congr rfl hdeg,sum_const,nsmul_eq_mul,Nat.cast_choose_two,points_card e hF h2 ht]
  push_cast
  field_simp
  ring

theorem field_bound (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (h2 : (2:F) ≠ 0)
    (hd : (Fintype.card F-1)*((Fintype.card F)^2+1) ≤ d)
    (hn : n ≤ (Fintype.card F)^4) :
    (Fintype.card F : ℝ)/(Fintype.card F+1) * (n.choose 2 : ℝ) ≤ pairMaximum d n := by
  have hd' : 0 < d := by
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    exact lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hd
  obtain ⟨t,ht⟩ := quadraticChar_exists_neg_one hF
  have he : Fintype.card (Axis F) ≤ Fintype.card (Fin d) := by
    rw [axis_card,Fintype.card_fin]
    exact hd
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  exact keep_fraction hd' _ (points e t) (points_sep e hF h2 ht)
    (by rw [points_card e hF h2 ht];exact hn) (contacts_exact e hF h2 ht).ge

theorem prime_bound {q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hd : (q-1)*(q^2+1) ≤ d) (hn : n ≤ q^4) :
    (q:ℝ)/(q+1) * (n.choose 2 : ℝ) ≤ pairMaximum d n := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hF : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro he
    have h : ((2:ℕ) : ZMod q) = 0 := by simpa using he
    rw [ringChar.spec,ZMod.ringChar_zmod_n] at h
    exact (not_le.mpr hq2) (Nat.le_of_dvd (by decide) h)
  simpa only [ZMod.card] using field_bound (ZMod q) hF h2
    (d := d) (n := n) (by simpa using hd) (by simpa using hn)

end Contact.Ovoid
