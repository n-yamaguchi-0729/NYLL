/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.MappedCycles
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Dimension shifts in sheaf cohomology

The long exact Ext sequence identifies the cohomology of successive
objects of cycles in an injective resolution. In degree zero it gives
a cokernel, which we will use to compute the positive derived functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

open CategoryTheory.Abelian HomologicalComplex

noncomputable section

namespace Resolution

variable {D : Type (u + 1)} [Category.{u} D] {T : GrothendieckTopology D}
  [HasSheafify T Ab.{u + 1}] [HasExt.{u + 1} (Sheaf T Ab.{u + 1})]
  {F G : Sheaf T Ab.{u + 1}} (I : InjectiveResolution F) (J : InjectiveResolution G)

/-- The coefficient functor for cohomology on this site. -/
abbrev H (T : GrothendieckTopology D) [HasSheafify T Ab.{u + 1}]
    [HasExt.{u + 1} (Sheaf T Ab.{u + 1})] (n : ℕ) : Sheaf T Ab.{u + 1} ⥤ Ab.{u + 1} :=
  Sheaf.functorH.{u + 1, u + 1, u, u + 1} T n

/-- Connecting homomorphism for one term of the resolution. -/
abbrev δ (i k : ℕ) :
    (H T k).obj (I.cocomplex.cycles (i + 1)) ⟶ (H T (k + 1)).obj (I.cocomplex.cycles i) :=
  AddCommGrpCat.ofHom (Sheaf.H.δ (shortExact I i) k (k + 1) rfl)

@[reassoc]
theorem δ_naturality (g : I.cocomplex ⟶ J.cocomplex) (i k : ℕ) :
    (H T k).map (cyclesMap g (i + 1)) ≫ δ J i k =
      δ I i k ≫ (H T (k + 1)).map (cyclesMap g i) := by
  apply ConcreteCategory.hom_ext
  exact fun x ↦ Sheaf.H.δ_naturality _ _ rfl (shortExact I i) (shortExact J i)
    (sequenceMap I J g i) x

instance (i k : ℕ) : Epi (δ I i k) := by
  rw [AddCommGrpCat.epi_iff_surjective]
  intro x
  have : Subsingleton ((sequence I i).X₂.H.{u + 1} (k + 1)) :=
    inferInstanceAs (Subsingleton ((I.cocomplex.X i).H.{u + 1} (k + 1)))
  exact Sheaf.H.longSequence_exact₁ (shortExact I i) x (Subsingleton.elim _ _) rfl

instance (i k : ℕ) : Mono (δ I i (k + 1)) := by
  rw [AddCommGrpCat.mono_iff_injective, injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := Sheaf.H.longSequence_exact₃ (shortExact I i) x rfl hx
  have : Subsingleton ((sequence I i).X₂.H.{u + 1} (k + 1)) :=
    inferInstanceAs (Subsingleton ((I.cocomplex.X i).H.{u + 1} (k + 1)))
  rw [Subsingleton.elim y 0, map_zero]
  rfl

instance (i k : ℕ) : IsIso (δ I i (k + 1)) :=
  Balanced.isIso_of_mono_of_epi _

/-- The first connecting map is the cokernel of the map on sections
induced by the differential to the next cycles. -/
def δIsCokernel (i : ℕ) :
    IsColimit (CokernelCofork.ofπ (δ I i 0) (f := (H T 0).map (I.cocomplex.toCycles i (i + 1)))
      ((Sheaf.H.longSequence_exact (shortExact I i) 0 1 rfl).zero 1)) := by
  let S := Sheaf.H.longSequence_exact₃'.{u + 1} (shortExact I i) 0 1 rfl
  exact @ShortComplex.Exact.gIsCokernel _ _ _ _ _ S (inferInstanceAs (Epi (δ I i 0)))

end Resolution

end

end EtaleHomotopy
