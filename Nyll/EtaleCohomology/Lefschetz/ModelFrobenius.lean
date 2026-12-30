/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ArithmeticFrobeniusInverse

/-!
# Geometric Frobenius in a given Cartesian square

The variety obtained after descent comes with a Cartesian square. We
use the endomorphism on that same variety, even if the chosen pullback
in the category of schemes has a different underlying object.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Frobenius

namespace EtaleCohomology.Lefschetz

variable {k K : Type u} [Field k] [Fintype k] [Field K] [Algebra k K]
    {X X₀ : Scheme.{u}} {e : X ⟶ X₀} {c : X ⟶ Spec (.of K)} {f : X₀ ⟶ Spec (.of k)}
    (sq : IsPullback e c f (specAlgebraMap k K))
    (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

/-- The base change of the Frobenius of the model in a specified square. -/
def modelFrobenius : X ⟶ X :=
  sq.lift (e ≫ (geometricFrobenius (Over.mk f) p q hcard).left) c
    (by
      have hw : (geometricFrobenius (Over.mk f) p q hcard).left ≫ f = f :=
        (geometricFrobenius (Over.mk f) p q hcard).w
      rw [Category.assoc, hw, sq.w])

/-- On the model the lifted morphism is the iterated absolute Frobenius. -/
theorem modelFrobenius_comp_model :
    modelFrobenius sq p q hcard ≫ e =
      e ≫ absoluteFrobeniusPow X₀ p (isInCharacteristic_of_over (Over.mk f)) q :=
  sq.lift_fst _ _ _

/-- The lifted morphism acts trivially on the new ground field. -/
theorem modelFrobenius_comp_base : modelFrobenius sq p q hcard ≫ c = c :=
  sq.lift_snd _ _ _

/-- Comparison with the endomorphism used to define Frobenius weights. -/
theorem geometricFrobeniusBaseChange_comp_modelIso :
    geometricFrobeniusBaseChange (Over.mk f) K p q hcard ≫ sq.isoPullback.inv =
      sq.isoPullback.inv ≫ modelFrobenius sq p q hcard := by
  apply sq.hom_ext
  · rw [Category.assoc, sq.isoPullback_inv_fst, Category.assoc,
      modelFrobenius_comp_model, ← Category.assoc, sq.isoPullback_inv_fst]
    exact geometricFrobeniusBaseChange_comp_fst (Over.mk f) K p q hcard
  · rw [Category.assoc, sq.isoPullback_inv_snd, Category.assoc,
      modelFrobenius_comp_base, sq.isoPullback_inv_snd]
    exact geometricFrobeniusBaseChange_comp_snd (Over.mk f) K p q hcard

/-- An ambient open whose support is pulled back from the model is
stable under the geometric Frobenius endomorphism. -/
theorem exists_modelFrobenius_open (U : X.Opens) (T : Set X₀)
    (hU : Set.range U.ι.base = e.base ⁻¹' T) :
    ∃ g : U.toScheme ⟶ U.toScheme, g ≫ U.ι = U.ι ≫ modelFrobenius sq p q hcard := by
  have ht : ∀ x : X, e (modelFrobenius sq p q hcard x) = e x := by
    intro x
    rw [← Scheme.Hom.comp_apply, modelFrobenius_comp_model]
    have hf (n : ℕ) :
        absoluteFrobeniusPow X₀ p (isInCharacteristic_of_over (Over.mk f)) n (e x) = e x := by
      induction n with
      | zero => rw [absoluteFrobeniusPow_zero]; rfl
      | succ n ih =>
        rw [absoluteFrobeniusPow_succ_eq_comp, Scheme.Hom.comp_apply, absoluteFrobenius_apply, ih]
    exact hf q
  have hr : Set.range (U.ι ≫ modelFrobenius sq p q hcard).base ⊆ Set.range U.ι.base := by
    rw [hU]
    rintro _ ⟨x, rfl⟩
    change e (modelFrobenius sq p q hcard (U.ι x)) ∈ T
    rw [ht]
    exact hU.subset ⟨x, rfl⟩
  exact ⟨IsOpenImmersion.lift U.ι _ hr, IsOpenImmersion.lift_fac _ _ _⟩

variable {Y Y₀ : Scheme.{u}} {d : Y ⟶ Y₀} {b : Y ⟶ Spec (.of K)} {g : Y₀ ⟶ Spec (.of k)}
    (sr : IsPullback d b g (specAlgebraMap k K))

/-- A map compatible with the models commutes with the geometric Frobenius actions. -/
theorem modelFrobenius_naturality (j : Y ⟶ X) (j₀ : Y₀ ⟶ X₀)
    (hj : j ≫ e = d ≫ j₀) (hb : j ≫ c = b) :
    modelFrobenius sr p q hcard ≫ j = j ≫ modelFrobenius sq p q hcard := by
  apply sq.hom_ext
  · rw [Category.assoc, hj, ← Category.assoc, modelFrobenius_comp_model, Category.assoc,
      Category.assoc j, modelFrobenius_comp_model, ← Category.assoc j, hj, Category.assoc]
    exact congrArg (fun a => d ≫ a)
      (absoluteFrobeniusPow_naturality j₀ p (isInCharacteristic_of_over (Over.mk g))
        (isInCharacteristic_of_over (Over.mk f)) q)
  · rw [Category.assoc, hb, modelFrobenius_comp_base, Category.assoc, modelFrobenius_comp_base, hb]

end EtaleCohomology.Lefschetz
