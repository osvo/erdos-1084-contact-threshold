import ContactSqueeze
import ContactMid

/-!
# Sharp leading constant in the growing-dimension regime

The finite upper bound uses an odd prime. We expose the asymptotic
prime input explicitly. On a sequence of prime cubes no prime-gap result
is required.
-/

noncomputable section
namespace Contact
open Filter Topology

theorem gap_asymptotic (d n q : ℕ → ℕ)
    (hd : Tendsto d atTop atTop) (hn : Tendsto n atTop atTop)
    (hs : Tendsto (fun i => (d i : ℝ) / n i) atTop (𝓝 0))
    (hp : ∀ᶠ i in atTop, (q i).Prime ∧ 2 < q i ∧
        (q i-1)*((q i)^2+1) ≤ d i ∧ n i ≤ (q i)^4)
    (hq : Tendsto (fun i => (q i : ℝ) / third (d i)) atTop (𝓝 1)) :
    Tendsto (fun i => relativeGap (d i) (n i)) atTop (𝓝 1) := by
  obtain ⟨k,hsize,hk,hr⟩ := intermediate_exists d n hd hn hs
  exact gap_squeeze d n k q hd hsize hk hr hp hq

theorem ambient_cube (q : ℕ) : (q-1)*(q^2+1) ≤ q^3 := by
  cases q with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel]
    nlinarith

theorem gap_from_primes (d n q : ℕ → ℕ) {γ : ℝ} (hg : 0 < γ)
    (hd : Tendsto d atTop atTop) (hn : Tendsto n atTop atTop)
    (hs : Tendsto (fun i => (d i : ℝ) / n i) atTop (𝓝 0))
    (hsize : ∀ᶠ i in atTop, (n i : ℝ) ≤ (1-γ) * (third (d i))^4)
    (hp : ∀ᶠ i in atTop, (q i).Prime ∧ 2 < q i ∧ (q i)^3 ≤ d i)
    (hq : Tendsto (fun i => (q i : ℝ) / third (d i)) atTop (𝓝 1)) :
    Tendsto (fun i => relativeGap (d i) (n i)) atTop (𝓝 1) := by
  apply gap_asymptotic d n q hd hn hs _ hq
  have ht := (hq.pow 4).eventually (Ioi_mem_nhds (show 1 - γ < (1:ℝ)^4 by linarith))
  filter_upwards [hp,ht,hsize,hd.eventually (eventually_gt_atTop 0)] with i h hi hsi hdi
  refine ⟨h.1,h.2.1,(ambient_cube _).trans h.2.2,?_⟩
  change 1 - γ < ((q i : ℝ) / third (d i))^4 at hi
  rw [div_pow,lt_div_iff₀ (pow_pos (third_pos (by exact_mod_cast hdi)) 4)] at hi
  exact_mod_cast (hsi.trans hi.le)

theorem third_cube (x : ℝ) (hx : 0 ≤ x) : third (x^3) = x := by
  rw [third, ← Real.rpow_natCast_mul hx]
  norm_num

theorem prime_cube_asymptotic (n q : ℕ → ℕ)
    (hq : Tendsto q atTop atTop) (hn : Tendsto n atTop atTop)
    (hs : Tendsto (fun i => (q i : ℝ)^3 / n i) atTop (𝓝 0))
    (hp : ∀ᶠ i in atTop, (q i).Prime ∧ n i ≤ (q i)^4) :
    Tendsto (fun i => relativeGap ((q i)^3) (n i)) atTop (𝓝 1) := by
  have hd : Tendsto (fun i => (q i)^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp hq
  refine gap_asymptotic _ n q hd hn ?_ ?_ ?_
  · simpa only [Nat.cast_pow] using hs
  · filter_upwards [hp,hq.eventually (eventually_gt_atTop 2)] with i h hi
    exact ⟨h.1,hi,ambient_cube _,h.2⟩
  · apply (tendsto_const_nhds (x := (1:ℝ))).congr'
    filter_upwards [hq.eventually (eventually_gt_atTop 0)] with i hi
    simp only [Nat.cast_pow, third_cube _ (Nat.cast_nonneg _), div_self (by positivity : (q i : ℝ) ≠ 0)]

end Contact
