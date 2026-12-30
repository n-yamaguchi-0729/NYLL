/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.DimensionShift

/-!
# Cohomology of the complex of sections

The cokernel descriptions of the first connecting homomorphism
and of cochain cohomology have identical source maps. Comparing them
yields an isomorphism natural for maps of resolutions.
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

variable [PreservesFiniteLimits (H T 0)]

/-- For the resolution with coefficients in sections, the cohomology
of the mapped complex in positive degree is the first cohomology
of the preceding object of cycles. -/
def firstIso (i : ℕ) :
    (mapped (H T 0) I.cocomplex).homology (i + 1) ≅ (H T 1).obj (I.cocomplex.cycles i) :=
  (πIsCokernel (H T 0) I.cocomplex i).coconePointUniqueUpToIso (δIsCokernel I i)

@[reassoc]
theorem π_firstIso (i : ℕ) :
    π (H T 0) I.cocomplex (i + 1) ≫ (firstIso I i).hom = δ I i 0 :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (πIsCokernel (H T 0) I.cocomplex i) (δIsCokernel I i) WalkingParallelPair.one

@[reassoc]
theorem firstIso_naturality (g : I.cocomplex ⟶ J.cocomplex) (i : ℕ) :
    homologyMap (((H T 0).mapHomologicalComplex (.up ℕ)).map g) (i + 1) ≫
      (firstIso J i).hom =
        (firstIso I i).hom ≫ (H T 1).map (cyclesMap g i) := by
  rw [← cancel_epi (π (H T 0) I.cocomplex (i + 1)), ← Category.assoc,
    π_naturality, Category.assoc, π_firstIso, δ_naturality, ← Category.assoc
      (π (H T 0) I.cocomplex (i + 1)), π_firstIso]

end Resolution

end

end EtaleHomotopy
