/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.FiniteMonodromy
public import Nyll.EtaleCohomology.Families.SectionBaseChange

/-!
# The monodromy modules of a base-changed family

Restriction of a proper smooth family's monodromy along a change of
base is computed by the base-changed family. The path is fixed once,
independently of the degree and of the coefficient level.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open Stacks.EtaleCohomology Stacks.ConstantSheaf EtaleCohomology.Classical
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

section

variable {C D E F G : Type*}
    [Category* C] [Category* D] [Category* E] [Category* F] [Category* G]
    (L : C ⥤ D) (R : C ⥤ E) (U : D ⥤ F) (V : E ⥤ G)
    (Q : F ⥤ G) (α : (L ⋙ U) ⋙ Q ⟶ R ⋙ V)

/-- Comparison at a coefficient object, with the source and target
written as successive images under the functors of the square. -/
def coefficientComparisonIso (A : C) [IsIso (α.app A)] :
    Q.obj (U.obj (L.obj A)) ≅ V.obj (R.obj A) :=
  asIso (α.app A)

/-- Naturality for a morphism between two coefficients where comparison is invertible. -/
theorem coefficientComparisonIso_naturality {A D' : C}
    [IsIso (α.app A)] [IsIso (α.app D')]
    (a : A ⟶ D') :
    Q.map (U.map (L.map a)) ≫ (coefficientComparisonIso L R U V Q α D').hom =
      (coefficientComparisonIso L R U V Q α A).hom ≫ V.map (R.map a) :=
  α.naturality a

end

section

variable {X X' Y Z : Scheme.{u}}

variable (f : Z ⟶ Y) (g : X ⟶ Y) [IsProper g]
    (g' : X' ⟶ Z) (p : X' ⟶ X) (s : IsPullback p g' g f) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ)

/-- Proper base change for cyclic coefficients over an arbitrary base. -/
def imageBaseChange (r : ℕ) :
    (smallEtalePullbackAb f).obj (((smallEtalePushforwardAb g).rightDerived i).obj
      ((liftedConstant X).obj (ellPowerCoefficients ℓ r))) ≅
    ((smallEtalePushforwardAb g').rightDerived i).obj
      ((liftedConstant X').obj (ellPowerCoefficients ℓ r)) :=
  have := level_baseChange f g g' p s ℓ i r
  coefficientComparisonIso (liftedConstant X) (liftedConstant X')
    ((smallEtalePushforwardAb g).rightDerived i) ((smallEtalePushforwardAb g').rightDerived i)
    (smallEtalePullbackAb f) (constantBaseChange f g g' p s.w.symm i)
    (ellPowerCoefficients ℓ r)

/-- This isomorphism compares the original reduction maps. -/
theorem imageBaseChange_reduction (r : ℕ) :
    (smallEtalePullbackAb f).map (imageReduction g ℓ i r) ≫
        (imageBaseChange f g g' p s ℓ i r).hom =
      (imageBaseChange f g g' p s ℓ i (r + 1)).hom ≫ imageReduction g' ℓ i r :=
  have := level_baseChange f g g' p s ℓ i r
  have := level_baseChange f g g' p s ℓ i (r + 1)
  coefficientComparisonIso_naturality
    (A := ellPowerCoefficients ℓ (r + 1)) (D' := ellPowerCoefficients ℓ r)
    (liftedConstant X) (liftedConstant X')
    ((smallEtalePushforwardAb g).rightDerived i) ((smallEtalePushforwardAb g').rightDerived i)
    (smallEtalePullbackAb f) (constantBaseChange f g g' p s.w.symm i)
    (AddCommGrpCat.ofHom (ellPowerReduction ℓ r))

end

variable (B : BigEtaleSite.{u}) {Y Z : B.Scheme} [ConnectedSpace Y.obj] [ConnectedSpace Z.obj]
    (f : Z ⟶ Y) (x : GeometricPoint Y.obj) (z : GeometricPoint Z.obj)
    (t : finiteEtaleFiberFunctor x ≅ finiteEtaleFiberFunctor (z.map f.hom))

section

variable {F G : Sheaf Y.obj.smallEtaleTopology Ab.{u + 1}}
    {F' G' : Sheaf Z.obj.smallEtaleTopology Ab.{u + 1}}
    (hF : IsFiniteSystem B Y F) (hF' : IsFiniteSystem B Z F')
    (u : (smallEtalePullbackAb f.hom).obj F ≅ F')

/-- Transport a finite system first along the path, then along the
comparison over the new base. -/
def sectionPathBaseChange :
    (sectionModule B Y x hF).obj.obj.obj.V ≃+ (sectionModule B Z z hF').obj.obj.obj.V :=
  (sectionPath B t hF).trans (sectionBaseChange B f z hF hF' u)

/-- Path transport followed by base change intertwines the monodromy actions. -/
theorem sectionPathBaseChange_action (γ : EtaleFundamentalGroup Z.obj z)
    (v : (sectionModule B Y x hF).obj.obj.obj.V) :
    sectionPathBaseChange B f x z t hF hF' u
      (((sectionModule B Y x hF).obj.obj.obj.ρ
        (etaleFundamentalGroupBasePointHom t (etaleFundamentalGroupMap f.hom z γ))).asHom v) =
    ((sectionModule B Z z hF').obj.obj.obj.ρ γ).asHom
      (sectionPathBaseChange B f x z t hF hF' u v) := by
  simp only [sectionPathBaseChange, AddEquiv.trans_apply, sectionPath_action]
  exact sectionBaseChange_action B f z hF hF' u γ (sectionPath B t hF v)

/-- Transport respects every square commuting with the two comparisons. -/
theorem sectionPathBaseChange_naturality
    (hG : IsFiniteSystem B Y G) (hG' : IsFiniteSystem B Z G')
    (v : (smallEtalePullbackAb f.hom).obj G ≅ G') (a : F ⟶ G) (b : F' ⟶ G')
    (hab : (smallEtalePullbackAb f.hom).map a ≫ v.hom = u.hom ≫ b)
    (w : (sectionModule B Y x hF).obj.obj.obj.V) :
    sectionPathBaseChange B f x z t hG hG' v ((sectionModuleMap B hF hG a x).hom.hom.hom.hom w) =
      (sectionModuleMap B hF' hG' b z).hom.hom.hom.hom
        (sectionPathBaseChange B f x z t hF hF' u w) := by
  simp only [sectionPathBaseChange, AddEquiv.trans_apply, sectionPath_naturality]
  exact sectionBaseChange_naturality B f z hF hF' u hG hG' v a b hab (sectionPath B t hF w)

end

variable {X X' : Scheme.{u}} (g : X ⟶ Y.obj) [IsProper g] [Smooth g]
    (g' : X' ⟶ Z.obj) [IsProper g'] [Smooth g'] (p : X' ⟶ X) (s : IsPullback p g' g f.hom)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : Γ(X, ⊤))) (hℓ' : IsUnit (ℓ : Γ(X', ⊤)))
    (i : ℕ)

/-- The comparison at the chosen two geometric points. -/
def imageTransport (r : ℕ) :
    (sectionModule B Y x (isFiniteSystem_level B Y g hℓ i r)).obj.obj.obj.V ≃+
      (sectionModule B Z z (isFiniteSystem_level B Z g' hℓ' i r)).obj.obj.obj.V :=
  sectionPathBaseChange B f x z t (isFiniteSystem_level B Y g hℓ i r)
    (isFiniteSystem_level B Z g' hℓ' i r) (imageBaseChange f.hom g g' p s ℓ i r)

/-- The comparison respects monodromy along the chosen path over the given map. -/
theorem imageTransport_action (r : ℕ) (γ : EtaleFundamentalGroup Z.obj z)
    (v : (sectionModule B Y x (isFiniteSystem_level B Y g hℓ i r)).obj.obj.obj.V) :
    imageTransport B f x z t g g' p s hℓ hℓ' i r
      (((sectionModule B Y x (isFiniteSystem_level B Y g hℓ i r)).obj.obj.obj.ρ
        (etaleFundamentalGroupBasePointHom t (etaleFundamentalGroupMap f.hom z γ))).asHom v) =
    ((sectionModule B Z z (isFiniteSystem_level B Z g' hℓ' i r)).obj.obj.obj.ρ γ).asHom
      (imageTransport B f x z t g g' p s hℓ hℓ' i r v) :=
  sectionPathBaseChange_action B f x z t (isFiniteSystem_level B Y g hℓ i r)
    (isFiniteSystem_level B Z g' hℓ' i r) (imageBaseChange f.hom g g' p s ℓ i r) γ v

/-- The comparison is simultaneous for the entire inverse system. -/
theorem imageTransport_reduction (r : ℕ)
    (v : (sectionModule B Y x (isFiniteSystem_level B Y g hℓ i (r + 1))).obj.obj.obj.V) :
    imageTransport B f x z t g g' p s hℓ hℓ' i r
      ((sectionModuleMap B (isFiniteSystem_level B Y g hℓ i (r + 1))
        (isFiniteSystem_level B Y g hℓ i r) (imageReduction g ℓ i r) x).hom.hom.hom.hom v) =
    (sectionModuleMap B (isFiniteSystem_level B Z g' hℓ' i (r + 1))
      (isFiniteSystem_level B Z g' hℓ' i r) (imageReduction g' ℓ i r) z).hom.hom.hom.hom
        (imageTransport B f x z t g g' p s hℓ hℓ' i (r + 1) v) :=
  sectionPathBaseChange_naturality B f x z t
    (isFiniteSystem_level B Y g hℓ i (r + 1)) (isFiniteSystem_level B Z g' hℓ' i (r + 1))
    (imageBaseChange f.hom g g' p s ℓ i (r + 1)) (isFiniteSystem_level B Y g hℓ i r)
    (isFiniteSystem_level B Z g' hℓ' i r) (imageBaseChange f.hom g g' p s ℓ i r)
    (imageReduction g ℓ i r) (imageReduction g' ℓ i r)
    (imageBaseChange_reduction f.hom g g' p s ℓ i r) v

end EtaleCohomology.Families
