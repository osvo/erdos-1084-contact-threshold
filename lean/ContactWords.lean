import ContactConic

/-!
# The classical ovoid code as a family of quadratic functions
-/

noncomputable section
namespace Contact.Ovoid
open Finset
abbrev Msg (F : Type*) := F × F × F × F
abbrev Slot (F : Type*) := Option (F × F)

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {t a u v b : F}

def evalAt (t a u v b : F) (z : F × F) : F :=
  a*(z.1^2-t*z.2^2) + u*z.1 + v*z.2 + b

def value (t : F) (w : Msg F) : Slot F → F
  | none => w.1
  | some z => evalAt t w.1 w.2.1 w.2.2.1 w.2.2.2 z

def roots (t a u v b : F) : Finset (F × F) :=
  univ.filter fun z => evalAt t a u v b z = 0

def shift (t a u v : F) : F × F := (u/(2*a),-v/(2*a*t))

def exceptional (t a u v : F) : F :=
  a * ((shift t a u v).1^2 - t * (shift t a u v).2^2)

def rare (t : F) (w : Msg F) : Prop :=
  if w.1 = 0 then w.2.1 = 0 ∧ w.2.2.1 = 0 ∧ w.2.2.2 ≠ 0
  else w.2.2.2 = exceptional t w.1 w.2.1 w.2.2.1

section
omit [Fintype F] [DecidableEq F]

theorem value_sub (t : F) (w w' : Msg F) (z : Slot F) :
    value t (w-w') z = value t w z - value t w' z := by
  cases z with
  | none => rfl
  | some z => simp only [value,evalAt,Prod.fst_sub,Prod.snd_sub]; ring

theorem complete_square (h2 : (2:F) ≠ 0) (ht : t ≠ 0) (ha : a ≠ 0)
    (u v b : F) (z : F × F) :
    evalAt t a u v b z = a * ((z+shift t a u v).1^2 - t * (z+shift t a u v).2^2) -
      (exceptional t a u v - b) := by
  simp only [evalAt,exceptional,shift,Prod.fst_add,Prod.snd_add]
  field_simp
  ring

end

theorem quad_card (h2 : (2:F) ≠ 0) (ht : t ≠ 0) (ha : a ≠ 0) (u v b : F) :
    (roots t a u v b).card = (level t ((exceptional t a u v - b)/a)).card := by
  have he (z : F × F) : z ∈ roots t a u v b ↔
      z+shift t a u v ∈ level t ((exceptional t a u v - b)/a) := by
    simp only [roots,level,mem_filter,mem_univ,true_and,complete_square h2 ht ha,
      sub_eq_zero,eq_div_iff ha]
    rw [mul_comm a]
  refine card_bij (fun z _ => z + shift t a u v) (fun z hz => (he z).mp hz)
    (fun _ _ _ _ h => add_right_cancel h) ?_
  intro z hz
  exact ⟨z-shift t a u v,(he _).mpr (by simpa using hz),sub_add_cancel _ _⟩

theorem affine_card (t b : F) (h : u ≠ 0 ∨ v ≠ 0) :
    (roots t 0 u v b).card = Fintype.card F := by
  have he (x y : F) : (x,y) ∈ roots t 0 u v b ↔ u*x + v*y + b = 0 := by
    simp [roots,evalAt]
  rw [← card_univ]
  rcases h with hu|hv
  · refine card_bij (fun z _ => z.2) (fun _ _ => mem_univ _) ?_ ?_
    · rintro ⟨x,y⟩ hxy ⟨x',y'⟩ hxy' hy
      change y = y' at hy
      subst y'
      rw [he] at hxy hxy'
      exact Prod.ext (mul_left_cancel₀ hu (by linear_combination hxy-hxy')) rfl
    intro y _
    refine ⟨((-(v*y+b))/u,y),(he _ _).mpr ?_,rfl⟩
    rw [mul_div_cancel₀ _ hu]
    ring
  refine card_bij (fun z _ => z.1) (fun _ _ => mem_univ _) ?_ ?_
  · rintro ⟨x,y⟩ hxy ⟨x',y'⟩ hxy' hx
    change x = x' at hx
    subst x'
    rw [he] at hxy hxy'
    exact Prod.ext rfl (mul_left_cancel₀ hv (by linear_combination hxy-hxy'))
  intro x _
  refine ⟨(x,(-(u*x+b))/v),(he _ _).mpr ?_,rfl⟩
  rw [mul_div_cancel₀ _ hv]
  ring

end Contact.Ovoid
