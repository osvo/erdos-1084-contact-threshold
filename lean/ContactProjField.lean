import ContactProjFiber

/-!
# Additive projections between binary fields
-/

noncomputable section
namespace Contact.Projected
open scoped Classical

theorem exists_projection {F K : Type} [Field F] [Field K]
    [Module (ZMod 2) F] [Module (ZMod 2) K]
    [Finite F] [Finite K]
    {s m : ℕ} (hf : Module.finrank (ZMod 2) F = m) (hk : Module.finrank (ZMod 2) K = s)
    (hsm : s ≤ m) : ∃ π : F →+ K, Function.Surjective π := by
  let e := LinearEquiv.ofFinrankEq (R := ZMod 2) F (Fin m → ZMod 2) (by simpa using hf)
  let f := LinearEquiv.ofFinrankEq (R := ZMod 2) K (Fin s → ZMod 2) (by simpa using hk)
  let i := Fin.castLEEmb hsm
  let p : (Fin m → ZMod 2) →+ (Fin s → ZMod 2) :=
    { toFun := fun v j => v (i j)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨f.symm.toLinearMap.toAddMonoidHom.comp
    (p.comp e.toLinearMap.toAddMonoidHom),?_⟩
  have hp : Function.Surjective p := by
    intro w
    refine ⟨Function.extend i w (fun _ => 0), ?_⟩
    funext j
    exact i.injective.extend_apply w (fun _ : Fin m => (0:ZMod 2)) j
  exact f.symm.surjective.comp (hp.comp e.surjective)

end Contact.Projected
