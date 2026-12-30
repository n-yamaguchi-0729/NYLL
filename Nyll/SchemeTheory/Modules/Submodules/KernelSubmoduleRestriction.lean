/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Submodules.KernelSubmoduleScheme
public import Nyll.SchemeTheory.Modules.Submodules.SubmoduleRestrictionComparison
public import Nyll.SchemeTheory.Modules.Quasicoherent.QuasicoherentExtension

/-!
# Restricting the actual kernel subsheaf extension

The native kernel submodule and the geometric kernel have the same actual
inclusion. Transporting that comparison along open restriction gives the
embedded geometric restriction isomorphism needed for affine extraction
and for preservation of prescribed local generators.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Modules

/-- Restriction of the actual native kernel extension recovers the source
of the original monomorphism on the open subscheme. -/
def kernelSubmoduleExtensionRestrictIso
    {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (F : X.Modules) {G : U.Modules} (φ : G ⟶ F.restrict j) [Mono φ] :
    (submoduleAsModule (kernelSubmodule (submoduleExtensionMap j F φ))).restrict j ≅ G :=
  (restrictFunctor j).mapIso (kernelSubmoduleIso (submoduleExtensionMap j F φ)) ≪≫
    submoduleExtensionRestrictIso j F φ

/-- The recovered source has its original inclusion in the restricted ambient module. -/
theorem kernelSubmoduleExtensionRestrictIso_hom_ι
    {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (F : X.Modules) {G : U.Modules} (φ : G ⟶ F.restrict j) [Mono φ] :
    (kernelSubmoduleExtensionRestrictIso j F φ).hom ≫ φ =
      (restrictFunctor j).map
        (submoduleAsModuleInclusion (kernelSubmodule (submoduleExtensionMap j F φ))) := by
  let L := restrictFunctor j
  let ψ := submoduleExtensionMap j F φ
  let e := kernelSubmoduleIso ψ
  let d := submoduleExtensionRestrictIso j F φ
  exact (Category.assoc (L.map e.hom) d.hom φ).trans
    ((congrArg (fun t => L.map e.hom ≫ t)
      (submoduleExtensionRestrictIso_hom_ι j F φ)).trans
      ((L.map_comp e.hom (kernel.ι ψ)).symm.trans
        (congrArg L.map (kernelSubmoduleIso_hom_ι ψ))))

end AlgebraicGeometry.Scheme.Modules
