/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Spaces.Markings

/-!
# Retaining a subset of the labels

An embedding of ordered label sets gives a natural transformation on
markings. It commutes with restriction to arbitrary test objects.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Spaces

open CategoryTheory AlgebraicGeometry Opposite

universe u v w

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : X ⟶ Y)
  {ι κ τ : Type} (a : ι ↪ κ)

/-- Retaining coordinates along an embedding preserves disjointness after every base change. -/
def retain : (configuration p κ).toFunctor ⟶ (configuration p ι).toFunctor where
  app T := ↾fun s => ⟨(reindex p a).app T s.val, by
    apply (mem_configuration p _).mpr
    intro i j hij
    exact (mem_configuration p _).mp s.property (a i) (a j) (a.injective.ne hij)⟩
  naturality _ _ _ := rfl

theorem retain_over : retain p a ≫ structureMap p ι = structureMap p κ := rfl

theorem retain_comp (b : κ ↪ τ) : retain p b ≫ retain p a = retain p (a.trans b) := rfl

namespace Family

variable {D : Type w} [Category.{v} D] {r : D ⥤ BigFppfOver B S hS} (F : Family r)

/-- Keep the selected entries of a section over a test object. -/
def retainSection (a : ι ↪ κ) {d : D} (s : (F.configurations κ).Section d) :
    (F.configurations ι).Section d :=
  ⟨(retain (F.proj.app d) a).app (op (r.obj d)) s.val, s.property⟩

theorem retain_pull {d e : D} (g : d ⟶ e) (s : (F.configurations κ).Section e) :
    F.retainSection a ((F.configurations κ).pull g s) =
      (F.configurations ι).pull g (F.retainSection a s) := by
  apply ((F.configurations ι).sectionEquiv g).injective
  apply Subtype.ext
  change ((F.configurations ι).total.map g).app _
      (F.retainSection a ((F.configurations κ).pull g s)).val =
    ((F.configurations ι).total.map g).app _
      ((F.configurations ι).pull g (F.retainSection a s)).val
  rw [pull_apply]
  exact congrArg ((retain (F.proj.app e) a).app (op (r.obj d)))
    ((F.configurations κ).pull_apply g s)

/-- Forget the complementary labels on all tests of the family. -/
def select (a : ι ↪ κ) : F.markings κ ⟶ F.markings ι where
  app _ := ↾F.retainSection a
  naturality _ _ g := ConcreteCategory.hom_ext _ _ (F.retain_pull a g.unop)

theorem select_refl : F.select (Function.Embedding.refl ι) = 𝟙 (F.markings ι) := rfl

theorem select_comp (b : κ ↪ τ) : F.select b ≫ F.select a = F.select (a.trans b) := rfl

end Family

end Nyll.ModuliOfCurves.Spaces
