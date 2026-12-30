/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.GaloisIndex
public import StacksFrontier.AlgebraicGeometry.Etale.Morphisms.DescentFullyFaithful

/-!
# The self-pullback of a connected Galois cover

The pointed Galois index used in Corollary 1.5 satisfies the geometric
definition in the paper. The graphs of deck transformations form a
decomposition of the self-pullback into copies of the total scheme.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory AlgebraicGeometry

universe u

namespace EtaleHomotopy.PointedGaloisCover

variable {Y : Scheme.{u}} [ConnectedSpace Y] {y : GeometricPoint Y}
  (A : PointedGaloisCover y) (g : Aut A.obj)

/-- The graph of a deck transformation. -/
def sheet : A.obj.left ⟶ pullback A.obj.hom A.obj.hom :=
  pullback.lift (𝟙 _) g.asIso.hom.left
    ((Category.id_comp _).trans (MorphismProperty.Over.w _).symm)

@[reassoc]
theorem sheet_fst : sheet A g ≫ pullback.fst A.obj.hom A.obj.hom = 𝟙 _ :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem sheet_snd : sheet A g ≫ pullback.snd A.obj.hom A.obj.hom = g.asIso.hom.left :=
  pullback.lift_snd _ _ _

instance : IsOpenImmersion (sheet A g) :=
  isOpenImmersion_of_section_of_etale _ _ (sheet_fst A g)

/-- Every point of the self-pullback lies on a sheet. -/
theorem sheet_cover : ⨆ g, (sheet A g).opensRange = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨g, h, hz⟩ := exists_aut_mem_agreeLocus (A := A.obj) (pullback.fst A.obj.hom A.obj.hom)
    (pullback.snd A.obj.hom A.obj.hom) pullback.condition z
  let V := Scheme.Hom.agreeLocus A.obj.hom
    (pullback.fst A.obj.hom A.obj.hom ≫ g.asIso.hom.left)
    (pullback.snd A.obj.hom A.obj.hom) h
  have e : V.ι ≫ pullback.fst A.obj.hom A.obj.hom ≫ sheet A g = V.ι := by
    apply pullback.hom_ext
    · erw [Category.assoc, Category.assoc, sheet_fst, Category.comp_id]
    · rw [Category.assoc, Category.assoc, sheet_snd]
      exact Scheme.Hom.agreeLocus_ι_comp _ _ _ h
  apply TopologicalSpace.Opens.mem_iSup.mpr
  refine ⟨g, pullback.fst A.obj.hom A.obj.hom z, ?_⟩
  exact congrArg (fun k : V.toScheme ⟶ _ => k ⟨z, hz⟩) e

/-- Distinct deck transformations have disjoint graphs. -/
theorem sheet_disjoint {g h : Aut A.obj} (hne : g ≠ h) :
    Disjoint (sheet A g).opensRange (sheet A h).opensRange := by
  refine disjoint_iff.mpr (eq_bot_iff.mpr ?_)
  rintro z ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
  obtain ⟨w, _, _⟩ := Scheme.Pullback.exists_preimage_pullback a b hb.symm
  have : Nonempty (pullback (sheet A g) (sheet A h) : Scheme.{u}) := ⟨w⟩
  let s := pullback.fst (sheet A g) (sheet A h)
  let t := pullback.snd (sheet A g) (sheet A h)
  have e : s ≫ sheet A g = t ≫ sheet A h := pullback.condition
  have e₁ := congrArg (· ≫ pullback.fst A.obj.hom A.obj.hom) e
  have e₂ := congrArg (· ≫ pullback.snd A.obj.hom A.obj.hom) e
  rw [Category.assoc, Category.assoc, sheet_fst, sheet_fst, Category.comp_id,
    Category.comp_id] at e₁
  rw [Category.assoc, Category.assoc, sheet_snd, sheet_snd, ← e₁] at e₂
  exact (hne (aut_eq_of_comp_eq s e₂)).elim

/-- Disjoint union of the sheets is the full self-pullback. -/
instance : IsIso (Sigma.desc (f := fun _ : Aut A.obj => A.obj.left) (sheet A)) :=
  (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc
    (Cofan.mk (f := fun _ : Aut A.obj => A.obj.left) _ (sheet A))).mp
      (nonempty_isColimit_cofanMk_of _ (sheet_cover A) (fun _ _ h => sheet_disjoint A h))

/-- The Galois square is the coproduct of the graphs of the automorphisms. -/
def selfPullbackIso : (∐ fun _ : Aut A.obj => A.obj.left) ≅ pullback A.obj.hom A.obj.hom :=
  asIso (Sigma.desc (sheet A))

@[reassoc]
theorem ι_selfPullbackIso_hom :
    Sigma.ι (fun _ : Aut A.obj => A.obj.left) g ≫ (selfPullbackIso A).hom = sheet A g :=
  Sigma.ι_comp_desc _ _

end EtaleHomotopy.PointedGaloisCover
