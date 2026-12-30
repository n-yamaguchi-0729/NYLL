/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Util.WithWeakNamespace
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedBundleIsoPullbackOpenCover
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.AbelianSchemeBijectiveAlgebraMapSectionsPullback

/-! # Triviality of rigidified line bundles on an open cover -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

open GoodReductionJacobian

namespace RigidifiedLineBundle

/-- Isomorphism of two rigidified families can be tested on an open cover
of the parameter scheme, including covers indexed in a larger universe. -/
theorem isoOnCover {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (.of R)}
    {ε : SchemeHomOver (𝟙 _) f} (hA : AbelianSchemePropertyBundle R f)
    {T : Scheme.{0}} {t : T ⟶ Spec (.of R)} (𝒰 : T.OpenCover)
    (M N : RigidifiedLineBundle f ε t) :
    Nonempty (M.L ≅ N.L) ↔ ∀ j : 𝒰.I₀,
      let r : SchemeHomOver (𝒰.f j ≫ t) t := ⟨𝒰.f j, rfl⟩
      Nonempty ((M.pullbackAlong r).L ≅ (N.pullbackAlong r).L) := by
  let r (j : 𝒰.I₀) : SchemeHomOver (𝒰.f j ≫ t) t := ⟨𝒰.f j, rfl⟩
  refine ⟨fun i j => pullbackAlong_congr (r j) i, fun localIso => ?_⟩
  have : ∀ x : T, IsOpenImmersion (r (𝒰.idx x)).val := fun _ => inferInstance
  exact nonempty_iso_of_pullbackAlong_openCover_of_bijective_sections R f ε
    (fun B _ _ => hA.bijective_algebraMap_sections_pullback B) t
    (fun x : T => 𝒰.f (𝒰.idx x) ≫ t) (fun x => r (𝒰.idx x)) (fun x => ⟨x, 𝒰.covers x⟩)
    M N (fun x => localIso (𝒰.idx x))

theorem nonempty_iso_unit_iff_forall_openCover
    {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hA : AbelianSchemePropertyBundle R f)
    {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of R))
    (M : RigidifiedLineBundle f (L.one (𝟙 (Spec (CommRingCat.of R)))) g)
    {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (ψ : SchemeHomOver t g) (𝒰 : T.OpenCover) :
    Nonempty ((M.pullbackAlong ψ).L ≅
        (RigidifiedLineBundle.unit (c := f) (ε := L.one (𝟙 (Spec (CommRingCat.of R)))) t).L) ↔
      ∀ j : 𝒰.I₀, Nonempty ((M.pullbackAlong
          (⟨𝒰.f j ≫ ψ.val, by rw [Category.assoc, ψ.property]⟩ : SchemeHomOver (𝒰.f j ≫ t) g)).L ≅
        (RigidifiedLineBundle.unit (c := f) (ε := L.one (𝟙 (Spec (CommRingCat.of R))))
          (𝒰.f j ≫ t)).L) := by
  rw [isoOnCover hA 𝒰 (M.pullbackAlong ψ) (unit t)]
  refine forall_congr' fun j => ?_
  let r : SchemeHomOver (𝒰.f j ≫ t) t := ⟨𝒰.f j, rfl⟩
  let i := M.pullbackAlongPullbackAlongIso ψ r
  let u := Scheme.Modules.pullbackUnitIso (baseChangeSnd f r)
  exact ⟨Nonempty.map fun e => i.symm ≪≫ e ≪≫ u,
    Nonempty.map fun e => i ≪≫ e ≪≫ u.symm⟩

end RigidifiedLineBundle

end AlgebraicGeometry.RelPicard
