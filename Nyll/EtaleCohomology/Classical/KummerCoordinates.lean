/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ConstantRootsOfUnity
public import Nyll.EtaleCohomology.Classical.IntegralRoots

/-!
# Kummer coordinates over an integral base

A choice of additive coordinates on the roots in the coefficient
ring gives a morphism from a constant sheaf into the Kummer kernel.
The maps are described on the original constant generators, also
when the source and target characteristics of a base change differ.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace EtaleCohomology.KummerCoordinates

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}} {n : ℕ} {A : AddCommGrpCat.{u}}

/-- Evaluation of the structural ring homomorphism on global sections. -/
def scalar (c : X ⟶ Spec (.of R)) : R →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ c.appTop).hom

/-- Scalar evaluation is functorial in the scheme. -/
theorem scalar_comp (c : X ⟶ Spec (.of R)) (f : Y ⟶ X) :
    scalar (f ≫ c) = f.appTop.hom.comp (scalar c) := by
  unfold scalar
  rw [Scheme.Hom.comp_appTop]
  rfl

/-- Scalar evaluation is functorial in the coefficient ring. -/
theorem scalar_specMap {S : Type u} [CommRing S] (φ : R →+* S) (c : X ⟶ Spec (.of S)) :
    scalar (c ≫ Spec.map (CommRingCat.ofHom φ)) = (scalar c).comp φ := by
  unfold scalar
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

/-- The unit represented by a constant generator of the coefficient group. -/
def value (e : (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A ⟶
    etaleRootsOfUnitySheaf X n) (V : X.Etale) (a : A) :
    Additive ((Γ(V.left, ⊤) : Type u)ˣ) :=
  (kernel.ι (etaleMultiplicativeGroupPower X n)).hom.app (op V)
    (e.hom.app (op V) ((toSheafify X.smallEtaleTopology
      ((Functor.const X.Etaleᵒᵖ).obj A)).app (op V) a))

variable (c : X ⟶ Spec (.of R)) (χ : A ≃+ Additive (rootsOfUnity n R))

private def unitsPresheaf :
    (Functor.const X.Etaleᵒᵖ).obj A ⟶ (etaleMultiplicativeGroupSheaf X).obj where
  app V := AddCommGrpCat.ofHom
    ((((Units.map (scalar (V.unop.hom ≫ c)).toMonoidHom).comp
      (rootsOfUnity n R).subtype).toAdditive).comp χ.toAddMonoidHom)
  naturality {V W} f := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Additive.toMul.injective
    apply Units.ext
    change scalar (W.unop.hom ≫ c) (((χ a).toMul : Rˣ) : R) =
      f.unop.left.appTop (scalar (V.unop.hom ≫ c) (((χ a).toMul : Rˣ) : R))
    have h : W.unop.hom ≫ c = f.unop.left ≫ (V.unop.hom ≫ c) :=
      (congrArg (fun t => t ≫ c) f.unop.w).symm.trans (Category.assoc _ _ _)
    rw [h, scalar_comp]
    rfl

private def toUnits :
    (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A ⟶
      etaleMultiplicativeGroupSheaf X :=
  ⟨sheafifyLift X.smallEtaleTopology (unitsPresheaf c χ)
    (etaleMultiplicativeGroupSheaf X).property⟩

private theorem units_fac :
    toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj A) ≫
      (toUnits c χ).hom = unitsPresheaf c χ :=
  toSheafify_sheafifyLift _ _ _

private theorem units_power : toUnits c χ ≫ etaleMultiplicativeGroupPower X n = 0 := by
  let M := etaleMultiplicativeGroupSheaf X
  let p := (etaleMultiplicativeGroupPower X n).hom
  let η := toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj A)
  apply Sheaf.hom_ext
  apply sheafify_hom_ext X.smallEtaleTopology _ _ M.property
  change η ≫ ((toUnits c χ).hom ≫ p) = η ≫ (0 : _ ⟶ M.obj)
  rw [← Category.assoc, units_fac, comp_zero]
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro a
  apply Additive.toMul.injective
  change Units.map (scalar (V.unop.hom ≫ c)).toMonoidHom
      ((χ a).toMul : Rˣ) ^ n = 1
  rw [← map_pow, (mem_rootsOfUnity n _).mp (χ a).toMul.property, map_one]

/-- The structural map to the Kummer kernel for the chosen coordinates. -/
@[no_expose] def map :
    (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A ⟶
      etaleRootsOfUnitySheaf X n :=
  kernel.lift (etaleMultiplicativeGroupPower X n) (toUnits c χ) (units_power c χ)

/-- The structural map evaluates the actual root on each étale object. -/
theorem value_map (V : X.Etale) (a : A) :
    value (map c χ) V a =
      Additive.ofMul (Units.map (scalar (V.hom ≫ c)).toMonoidHom ((χ a).toMul : Rˣ)) := by
  let η := toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj A)
  let k := kernel.ι (etaleMultiplicativeGroupPower X n)
  have he : map c χ ≫ k = toUnits c χ := kernel.lift_ι _ _ _
  have h : η ≫ (map c χ ≫ k).hom = unitsPresheaf c χ := by
    rw [he]
    exact units_fac c χ
  exact ConcreteCategory.congr_hom (congrArg (fun t => t.app (op V)) h) a

end EtaleCohomology.KummerCoordinates
