import ContactDyadic
import ContactQuadratic

/-!
# A uniform construction in every dimension
-/

noncomputable section
namespace Contact.Projected

theorem norm_ready : NormProperty := by
  intro F E _ _ _ _ _ hE a ha l
  exact Contact.QNorm.fiber_card hE a ha l

theorem uniform_upper {x : ℝ} {d n : ℕ}
    (hx : 1 ≤ x) (hdx : (d:ℝ) ≤ x^3) (hn : 2*(n:ℝ) ≤ x*d) (hd : 0 < d) :
    deficit d n ≤ (8*x^2 / (d:ℝ)) * (n.choose 2 : ℝ) :=
  dyadic_bound norm_ready hx hdx hn hd

end Contact.Projected
