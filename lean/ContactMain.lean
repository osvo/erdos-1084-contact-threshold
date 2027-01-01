import ContactLimit
import ContactAsymptotic
import ContactSharpWindow

/-!
# Contact counts for congruent balls

The headline finite inequalities concern exactly the same extremum.
The arithmetic and analytic roles of the parameters are described in the paper.
-/

noncomputable section
namespace Contact

theorem two_sided_missing {d n k q : ℕ}
    (hd : 0 < d) (hk : 2*(d+1) < k) (hkn : k ≤ n)
    (hq : q.Prime) (hq2 : 2 < q) (hdq : (q-1)*(q^2+1) ≤ d) (hnq : n ≤ q^4) :
    ((n:ℝ)-k+1)^2 / (1 + third (ratio d k)) ≤ 2 * deficit d n ∧
    deficit d n ≤ (n.choose 2 : ℝ) / (q+1) :=
  ⟨missing_contacts hd hk hkn, deficit_upper hq hq2 hdq hnq⟩

open Filter Topology

/-- Asymptotic completeness, stated directly for the extremum of unordered pairs. -/
theorem almost_all_contacts (d n : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (hn : ∀ᶠ i in atTop, 2 ≤ n i) :
    Tendsto (fun i => (pairMaximum (d i) (n i):ℝ) / ((n i).choose 2:ℝ)) atTop (𝓝 1) ↔
    Tendsto (fun i => (n i:ℝ)^2 / (d i:ℝ)^3) atTop (𝓝 0) :=
  Sparse.contact_threshold d n hd hn

end Contact
