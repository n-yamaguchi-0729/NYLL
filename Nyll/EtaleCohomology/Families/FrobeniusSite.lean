/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.AdicPullback
public import Nyll.EtaleCohomology.Classical.PullbackSiteComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ArithmeticFrobeniusInverse
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction

/-!
# Geometric Frobenius and inverse arithmetic Frobenius on a fibre

The two morphisms of the geometric fibre are different. Composing one
with absolute Frobenius gives the other. The resulting isomorphism of
étale base-change functors identifies their pullbacks on each original
finite coefficient group.
-/

public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Stacks.Frobenius EtaleCohomology.Classical

namespace EtaleCohomology.Families

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
    (X : Over (Spec (.of k)))

private theorem galoisBaseChange_symm_comp (σ : K ≃ₐ[k] K) :
    galoisBaseChange X K σ.symm ≫ galoisBaseChange X K σ = 𝟙 _ := by
  have hσ : CommRingCat.ofHom σ.toAlgHom.toRingHom ≫
      CommRingCat.ofHom σ.symm.toAlgHom.toRingHom = 𝟙 (CommRingCat.of K) := by
    ext x
    exact σ.symm_apply_apply x
  apply pullback.hom_ext
  · rw [Category.assoc, galoisBaseChange_comp_fst, galoisBaseChange_comp_fst, Category.id_comp]
  rw [Category.assoc, galoisBaseChange_comp_snd, ← Category.assoc, galoisBaseChange_comp_snd,
    Category.assoc, ← Spec.map_comp, hσ, Spec.map_id, Category.comp_id, Category.id_comp]

variable [Fintype k] [Algebra.IsAlgebraic k K]
    (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

/-- The site isomorphism for the two Frobenius maps in the conventions
of the geometric-fibre weight theorem. -/
def frobeniusSiteIso :
    smallEtaleBaseChange (geometricFrobeniusBaseChange X K p q hcard) ≅
      smallEtaleBaseChange
        (galoisBaseChange X K (FiniteField.frobeniusAlgEquivOfAlgebraic k K).symm) := by
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k K
  let hX := isInCharacteristic_fieldBaseChange X K p
  let a := absoluteFrobeniusPow (fieldBaseChange X K) p hX q
  let b := galoisBaseChange X K σ.symm
  let r := geometricFrobeniusBaseChange X K p q hcard
  have hq := ne_zero_of_card_eq_pow hcard
  have hσ : ∀ x, σ x = x ^ p ^ q := by
    intro x
    rw [← hcard]
    rfl
  have hr : galoisBaseChange X K σ ≫ r = a :=
    galoisBaseChange_comp_geometricFrobeniusBaseChange X K p q hcard σ hσ
  have h : r = b ≫ a := by
    rw [← hr, ← Category.assoc, galoisBaseChange_symm_comp, Category.id_comp]
  let u : smallEtaleBaseChange r ≅ smallEtaleBaseChange a ⋙ smallEtaleBaseChange b :=
    eqToIso (congrArg smallEtaleBaseChange h) ≪≫ smallEtaleBaseChangeComp b a
  exact u ≪≫ Functor.isoWhiskerRight
    (absoluteFrobeniusPowEtaleSiteIso (fieldBaseChange X K) p hX hq).symm
    (smallEtaleBaseChange b) ≪≫ Functor.leftUnitor _

/-- Pullback by inverse arithmetic Frobenius on constants equals geometric
Frobenius at the given finite level. -/
theorem finiteLevel_galois_eq_geometricFrobenius (ℓ : ℕ) [Fact ℓ.Prime] (r i : ℕ)
    (v : finiteLevelCohomology (fieldBaseChange X K) ℓ r i) :
    finiteLevelCohomologyPullback ℓ
        (galoisBaseChange X K (FiniteField.frobeniusAlgEquivOfAlgebraic k K).symm) r i v =
      finiteLevelCohomologyPullback ℓ (geometricFrobeniusBaseChange X K p q hcard) r i v :=
  (etaleAbelianConstantCohomologyPullbackMap_siteIso (frobeniusSiteIso K X p q hcard)
    (ellPowerCoefficients ℓ r) i v).symm

end EtaleCohomology.Families
