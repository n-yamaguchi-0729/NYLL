/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Cohomology
public import Nyll.EtaleHomotopy.Pro.Cohomology.Evaluation

/-!
# Cochains for a constant local system

The cochains defined using a local system specialize to ordinary
simplicial cochains when the transition maps are identities. The
comparison is characterized by evaluation on simplices.
-/

@[expose] public section

open CategoryTheory Opposite Limits
open scoped Simplicial

universe w t u v s

namespace EtaleHomotopy.LocalSystem

variable {X Y Z : SSet.{u}} {A : Type s} [Category.{v} A]

variable [HasProducts.{u} A] [Preadditive A] (M : A) (X : SSet.{u})

/-- Degreewise comparison of the two products. -/
noncomputable def constantSectionsIso (n : ℕ) :
    (constant X M).sections ⦋n⦌ ≅ ((simplicialCochains M).obj (op X)).X n :=
  (productIsProduct (fun _ : X _⦋n⦌ ↦ M)).conePointUniqueUpToIso
    (cochainFanIsLimit M X n)

/-- The canonical comparison identifies the two evaluations. -/
theorem constantSectionsIso_hom_eval {n : ℕ} (x : X _⦋n⦌) :
    (constantSectionsIso M X n).hom ≫ cochainEval M X x = (constant X M).eval x :=
  (productIsProduct (fun _ : X _⦋n⦌ ↦ M)).conePointUniqueUpToIso_hom_comp
    (cochainFanIsLimit M X n) (Discrete.mk x)

/-- For a constant system, no transport is needed in the differential. -/
theorem constant_cochains_d_eval {n : ℕ} (x : X _⦋n + 1⦌) :
    (constant X M).cochains.d n (n + 1) ≫ (constant X M).eval x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (constant X M).eval (X.δ i x) := by
  refine ((constant X M).cochains_d_eval x).trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact congrArg ((-1 : ℤ) ^ i.val • ·) (Category.comp_id ((constant X M).eval (X.δ i x)))

/-- The two descriptions of the coboundary agree under the product
comparison. -/
theorem constantSectionsIso_comm (n : ℕ) :
    (constantSectionsIso M X n).hom ≫ ((simplicialCochains M).obj (op X)).d n (n + 1) =
      (constant X M).cochains.d n (n + 1) ≫ (constantSectionsIso M X (n + 1)).hom := by
  refine Fan.IsLimit.hom_ext (cochainFanIsLimit M X (n + 1)) _ _ fun x ↦ ?_
  erw [Category.assoc (constantSectionsIso M X n).hom,
    Category.assoc ((constant X M).cochains.d n (n + 1)), simplicialCochains_d_eval M X x,
    constantSectionsIso_hom_eval M X x, constant_cochains_d_eval M X x, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  erw [Preadditive.comp_zsmul, constantSectionsIso_hom_eval]
  rfl

/-- Cochains with the constant local system are ordinary simplicial cochains. -/
noncomputable def constantCochainsIso :
    (constant X M).cochains ≅ (simplicialCochains M).obj (op X) :=
  HomologicalComplex.Hom.isoOfComponents (constantSectionsIso M X) fun i j h ↦ by
    change i + 1 = j at h
    subst j
    exact constantSectionsIso_comm M X i

end EtaleHomotopy.LocalSystem
