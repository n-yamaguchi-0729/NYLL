/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.AlgebraicClosure
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.FiniteExtensions
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.FinitelyGeneratedFields
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.KernelExactness
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.KernelRecognition
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.KernelTransport
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.NormalSubgroups
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.QuadraticExtension
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.QuadraticFamily
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.QuadraticSpecialization
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.QuotientDescent
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.Slimness
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.SmallSubgroups
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.Tamagawa
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.GeometricQuotient
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.ProPKernel
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.Prosolvable.All
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.QuadraticCharacters
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.QuadraticGeometricImage
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.QuadraticKernel
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.QuadraticObstruction
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.QuadraticTransport

/-!
# Absolute Galois groups and arithmetic projections

Hilbertian fields have infinitely many quadratic extensions. The absolute
Galois group has no nontrivial normal subgroup contained in a small
subgroup. This recognizes geometric kernels and the induced isomorphisms
in arithmetic exact sequences.
-/
