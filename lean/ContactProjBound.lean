import ContactProjCount

/-!
# An upper bound on noncontacts from the projected norm code
-/

noncomputable section
namespace Contact.Projected
open Finset
open scoped Classical
variable {d b n : ℕ} {F E K : Type} [Field F] [Field E] [Field K]
  [Fintype F] [Fintype E] [Fintype K] [Algebra F E]

theorem geom (hE : Module.finrank F E = 2) (hQ : NormFibres F E)
    (π : F →+ K) (hπ : Function.Surjective π)
    (hb : Fintype.card F = Fintype.card K * b)
    (hlt : b < Fintype.card F) (e : Axis F E K ↪ Fin d)
    {w v : Msg F E K} (h : w ≠ v) :
    1 ≤ dist (realize π b e w) (realize π b e v) := by
  have hs := spanSq_pos hlt
  have hw := wt_lower hE hQ π hπ hb (w-v) (sub_ne_zero.mpr h)
  have he := distance π hlt e w v
  have hh := (one_le_div hs).mpr hw
  nlinarith [dist_nonneg (x := realize π b e w) (y := realize π b e v)]

theorem count_hit (π : F →+ K) (hlt : b < Fintype.card F)
    (e : Axis F E K ↪ Fin d) (w v : Msg F E K) :
    bond (realize π b e w) (realize π b e v) = hit π b (w-v) := by
  have hs := spanSq_pos hlt
  have he := distance π hlt e w v
  have hiff : dist (realize π b e w) (realize π b e v) = 1 ↔
      wt π b (w-v) = spanSq F b := by
    rw [← div_eq_one_iff_eq hs.ne',← he]
    constructor
    · intro h
      simp [h]
    · intro h
      nlinarith [dist_nonneg (x := realize π b e w) (y := realize π b e v)]
  simp only [bond,hit,hiff]

variable [Fintype (E →ₗ[F] F)]

theorem projected_bound (hE : Module.finrank F E = 2) (hQ : NormFibres F E)
    (π : F →+ K) (hπ : Function.Surjective π)
    (hb : Fintype.card F = Fintype.card K * b)
    (hlt : b < Fintype.card F)
    (hd : Fintype.card F^2 * (Fintype.card K-1) + (Fintype.card F-1) ≤ d)
    (hn : n ≤ Fintype.card F ^ 3 * Fintype.card K) :
    (1 - 1/(Fintype.card K:ℝ)) * (n.choose 2 : ℝ) ≤ pairMaximum d n := by
  have hdim : Fintype.card (Axis F E K) ≤ Fintype.card (Fin d) := by
    rw [axis_card hE K,Fintype.card_fin]
    exact hd
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hdim
  have hd' : 0 < d := by
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  let g := realize π b e
  have hg : Function.Injective g := by
    intro w v he
    by_contra hh
    have hu : 1 ≤ dist (g w) (g v) := geom hE hQ π hπ hb hlt e hh
    rw [he,dist_self] at hu
    norm_num at hu
  let s := univ.image g
  have hc : s.card = Fintype.card F ^ 3 * Fintype.card K := by
    unfold s
    rw [card_image_of_injective _ hg,card_univ,word_card hE K]
  have hs : Sep s := by
    intro x hx y hy hxy
    obtain ⟨w,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    exact geom hE hQ π hπ hb hlt e (fun h => hxy (congrArg _ h))
  have hv (x : Pt d) (hx : x ∈ s) :
      (Fintype.card F:ℝ)^3 * ((Fintype.card K:ℝ)-1) ≤ degree s x := by
    obtain ⟨w,_,rfl⟩ := mem_image.mp hx
    unfold degree s
    rw [sum_image hg.injOn]
    simp only [g,count_hit π hlt e]
    have hh := (Equiv.subLeft w).sum_comp (hit π b)
    change (∑ v, hit π b (w-v)) = ∑ v : Msg F E K, hit π b v at hh
    rw [hh]
    exact hits_lower hE hQ π hπ hb
  refine keep_fraction hd' _ s hs (by rwa [hc]) ?_
  have hh := sum_le_sum hv
  rw [sum_const,nsmul_eq_mul] at hh
  have hq : 1 ≤ (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos
  have hp : 0 < (Fintype.card K:ℝ) := by linarith
  rw [contacts,Nat.cast_choose_two]
  apply le_trans _ (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 2))
  have he : (1 - 1/(Fintype.card K:ℝ)) * s.card =
      (Fintype.card F:ℝ)^3 * ((Fintype.card K:ℝ)-1) := by
    rw [hc]
    push_cast
    field_simp
  have hn' : 0 ≤ 1 - 1/(Fintype.card K:ℝ) :=
    sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  rw [← he]
  nlinarith only [mul_nonneg hn' (Nat.cast_nonneg s.card)]

end Contact.Projected
