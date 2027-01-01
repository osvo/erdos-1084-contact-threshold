import ContactProjBound
import ContactProjField
import ContactRoot

/-!
# Binary fields and arbitrary dyadic alphabet sizes
-/

noncomputable section
namespace Contact.Projected
open Finset
open scoped Classical

def NormProperty : Prop :=
  ∀ (F E : Type) [Field F] [Field E] [Fintype F] [Fintype E] [Algebra F E],
    Module.finrank F E = 2 → NormFibres F E

theorem binary_bound (hQ : NormProperty) (m s d n : ℕ) (hs : 0 < s) (hsm : s ≤ m)
    (hd : (2^m)^2*(2^s-1) + (2^m-1) ≤ d) (hn : n ≤ (2^m)^3 * 2^s) :
    deficit d n ≤ (n.choose 2 : ℝ) / (2:ℝ)^s := by
  have hm : 0 < m := by omega
  let F := GaloisField 2 m
  let K := GaloisField 2 s
  let E := FiniteField.Extension F 2 2
  let : Fintype F := Fintype.ofFinite F
  let : Fintype E := Fintype.ofFinite E
  let : Fintype K := Fintype.ofFinite K
  let : Finite (E →ₗ[F] F) := Finite.of_injective (fun l : E →ₗ[F] F => (l : E → F))
    (fun x y h => LinearMap.ext (congrFun h))
  let : Fintype (E →ₗ[F] F) := Fintype.ofFinite _
  have hF : Fintype.card F = 2^m := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 m hm.ne'
  have hK : Fintype.card K = 2^s := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 s hs.ne'
  have hE : Module.finrank F E = 2 := FiniteField.finrank_extension F 2 2
  have hf : Module.finrank (ZMod 2) F = m := GaloisField.finrank 2 hm.ne'
  have hk : Module.finrank (ZMod 2) K = s := GaloisField.finrank 2 hs.ne'
  obtain ⟨π,hπ⟩ := exists_projection hf hk hsm
  have hb : Fintype.card F = Fintype.card K * 2^(m-s) := by
    rw [hF,hK,← pow_add,Nat.add_sub_of_le hsm]
  have hlt : 2^(m-s) < Fintype.card F := by
    rw [hF]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hu := projected_bound hE (hQ F E hE) π hπ hb hlt (d := d) (n := n)
    (by rwa [hF,hK]) (by rwa [hF,hK])
  rw [hK] at hu
  push_cast at hu
  unfold deficit
  linarith only [hu, show (1/(2:ℝ)^s) * (n.choose 2 : ℝ) =
    (n.choose 2 : ℝ)/(2:ℝ)^s by ring]

end Contact.Projected
