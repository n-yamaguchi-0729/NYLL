/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.KummerCoordinates
public import Nyll.EtaleCohomology.Classical.EllPowerCoordinates
public import Nyll.EtaleCohomology.Classical.ConstantRootsOfUnityNaturality

/-!
# Reduction in Kummer coordinates

Check comparisons of morphisms from constant sheaves directly on
the units representing their generators. This works with the actual
Kummer transition, including its change of exponent.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite
open EtaleCohomology.Classical

namespace EtaleCohomology.KummerCoordinates

variable {X : Scheme.{u}} {A B : AddCommGrpCat.{u}} {n m N : ℕ}

/-- A morphism from a constant sheaf to the Kummer kernel is determined
by its values on the original constant generators. -/
theorem ext {e d : (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A ⟶
    etaleRootsOfUnitySheaf X n} (h : ∀ (V : X.Etale) (a : A), value e V a = value d V a) :
    e = d := by
  apply (cancel_mono (kernel.ι (etaleMultiplicativeGroupPower X n))).mp
  apply Sheaf.hom_ext
  apply sheafify_hom_ext X.smallEtaleTopology _ _ (etaleMultiplicativeGroupSheaf X).property
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  exact h V.unop

/-- Precomposition by a map of coefficient groups can be evaluated
before or after sheafification. -/
theorem value_precomp (ρ : A ⟶ B)
    (e : (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj B ⟶
      etaleRootsOfUnitySheaf X n) (V : X.Etale) (a : A) :
    value ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map ρ ≫ e) V a =
      value e V (ρ a) := by
  have h := congrArg (fun t => t.app (op V))
    (toSheafify_naturality X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).map ρ))
  let k := kernel.ι (etaleMultiplicativeGroupPower X n)
  exact congrArg (fun z => k.hom.app (op V) (e.hom.app (op V) z))
    (ConcreteCategory.congr_hom h.symm a)

/-- The transition between Kummer kernels really is the power map on
the units used to express the constant generators. -/
theorem value_transition (hN : N = n * m)
    (e : (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A ⟶
      etaleRootsOfUnitySheaf X N) (V : X.Etale) (a : A) :
    value (e ≫ eqToHom (congrArg (etaleRootsOfUnitySheaf X) hN) ≫
      etaleKummerPowerTransition X n m) V a =
      Additive.ofMul ((value e V a).toMul ^ m) := by
  subst N
  rw [eqToHom_refl, Category.id_comp]
  let k (r : ℕ) := kernel.ι (etaleMultiplicativeGroupPower X r)
  have h : (e ≫ etaleKummerPowerTransition X n m) ≫ k n =
      e ≫ k (n * m) ≫ etaleMultiplicativeGroupPower X m := by
    rw [Category.assoc, etaleKummerPowerTransition, kernel.map, kernel.lift_ι]
  let η := (toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj A)).app (op V)
  exact ConcreteCategory.congr_hom (congrArg (fun t => t.hom.app (op V)) h) (η a)

/-- Reduction in a compatible system of cyclic coordinates commutes
with the original prime-power transition of Kummer kernels. -/
theorem reduction {R : Type u} [CommRing R] (c : X ⟶ Spec (.of R))
    {ℓ : ℕ} (d : EllPowerCoordinates R ℓ) (r : ℕ) :
    (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map
        (AddCommGrpCat.ofHom (ellPowerReduction ℓ r)) ≫ map c (d.equiv r) =
      map c (d.equiv (r + 1)) ≫ ellPowerKummerKernelTransition X ℓ r := by
  apply ext
  intro V x
  rw [value_precomp, value_map, ellPowerKummerKernelTransition,
    value_transition (pow_succ ℓ (r + 1)), value_map]
  apply Additive.toMul.injective
  apply Units.ext
  change scalar (V.hom ≫ c)
      (((d.equiv r (ellPowerReduction ℓ r x)).toMul : Rˣ) : R) =
    (scalar (V.hom ≫ c) (((d.equiv (r + 1) x).toMul : Rˣ) : R)) ^ ℓ
  rw [← map_pow, d.reduction]

end EtaleCohomology.KummerCoordinates
