/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ProP.H2CocycleExtensionSplitting

/-! # Splitting the actual cyclic cocycle extension without a prime hypothesis

The coefficient is the same original lifted Z/n and the extension is the
original H2CocycleExtension. The homogeneous boundary construction works at
every exponent; no field structure on the coefficient is used.
-/

public section

open scoped Topology

namespace JannsenWingberg

open CategoryTheory TopRep ContRepresentation ClassFieldTower ClassFieldTower.ProP
open ClassFieldTower.ProP.FreeProPH2Cocycle

noncomputable section

universe u

variable {p : ℕ}
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The normalized inhomogeneous primitive extracted from a homogeneous
degree-one cochain. -/
private def integralPrimitiveValue
    (z : Cohomology.trivialZModPCocyclesLifted p G 2)
    (c : (Cohomology.trivialZModPCochainsLifted p G).X 1) :
    C(G, FreeProPH2Cocycle.A p) :=
  ⟨fun g =>
      (((Cohomology.trivialZModPCochainsLifted p G).iCycles 2).hom z).1 1 1 1 -
        c.1 1 g,
    continuous_const.sub (c.1 1).continuous⟩

@[simp]
private theorem integralPrimitiveValue_apply
    (z : Cohomology.trivialZModPCocyclesLifted p G 2)
    (c : (Cohomology.trivialZModPCochainsLifted p G).X 1)
    (g : G) :
    integralPrimitiveValue z c g =
      (((Cohomology.trivialZModPCochainsLifted p G).iCycles 2).hom z).1 1 1 1 -
        c.1 1 g :=
  rfl

/-- A homogeneous boundary gives the multiplication formula needed for a
section of the associated cocycle extension. -/
private theorem integralPrimitiveValue_mul
    [LocallyCompactSpace G]
    (z : Cohomology.trivialZModPCocyclesLifted p G 2)
    (c : (Cohomology.trivialZModPCochainsLifted p G).X 1)
    (hc : ((Cohomology.trivialZModPCochainsLifted p G).d 1 2).hom c =
      ((Cohomology.trivialZModPCochainsLifted p G).iCycles 2).hom z)
    (g h : G) :
    integralPrimitiveValue z c (g * h) =
      integralPrimitiveValue z c g + integralPrimitiveValue z c h +
        normalizedCocycle z g h := by
  let X := Cohomology.trivialZModPLifted p G
  have hd := TopRep.homogeneousCochains.d_apply X 1 c
  have hdpoint := congrArg (fun tau => tau 1 g (g * h)) hd
  have hcpoint := congrArg (fun tau => tau.1 1 g (g * h)) hc
  rw [hdpoint] at hcpoint
  simp only [Nat.reduceAdd, TopRep.hom_d_succ, TopRep.d_zero,
    TopRep.hom_ofHom, ContIntertwiningMap.sub_apply,
    ContRepresentation.coind₁ι_toFun, ContRepresentation.coind₁Map_toFun,
    ContinuousMap.sub_apply, ContinuousMap.const_apply,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk] at hcpoint
  have hinv := homogeneousOneCochain_leftInvariant c g g (g * h)
  have hinv' : c.1 g (g * h) = c.1 1 h := by
    convert hinv.symm using 1
    group
  rw [hinv'] at hcpoint
  have hnorm : normalizedCocycle z g h =
      (((Cohomology.trivialZModPCochainsLifted p G).iCycles 2).hom z).1
          1 g (g * h) -
        (((Cohomology.trivialZModPCochainsLifted p G).iCycles 2).hom z).1
          1 1 1 :=
    rfl
  rw [integralPrimitiveValue_apply, integralPrimitiveValue_apply,
    integralPrimitiveValue_apply, hnorm]
  rw [← hcpoint]
  abel

/-- A chosen homogeneous primitive gives a continuous section of its cocycle
extension. -/
private noncomputable def integralCocycleSectionOfBoundary
    [LocallyCompactSpace G]
    (z : Cohomology.trivialZModPCocyclesLifted p G 2)
    (c : (Cohomology.trivialZModPCochainsLifted p G).X 1)
    (hc : ((Cohomology.trivialZModPCochainsLifted p G).d 1 2).hom c =
      ((Cohomology.trivialZModPCochainsLifted p G).iCycles 2).hom z) :
    G →ₜ* H2CocycleExtension z where
  toFun g := ⟨integralPrimitiveValue z c g, g⟩
  map_one' := by
    apply H2CocycleExtension.ext
    · change integralPrimitiveValue z c 1 = 0
      have hb := integralPrimitiveValue_mul z c hc 1 1
      rw [one_mul, normalizedCocycle_one_left] at hb
      apply add_left_cancel (a := integralPrimitiveValue z c 1)
      calc
        integralPrimitiveValue z c 1 + integralPrimitiveValue z c 1 =
            integralPrimitiveValue z c 1 + integralPrimitiveValue z c 1 + 0 :=
          (add_zero _).symm
        _ = integralPrimitiveValue z c 1 := hb.symm
        _ = integralPrimitiveValue z c 1 + 0 := (add_zero _).symm
    · rfl
  map_mul' g h := by
    apply H2CocycleExtension.ext
    · exact integralPrimitiveValue_mul z c hc g h
    · rfl
  continuous_toFun := by
    rw [continuous_induced_rng]
    exact (integralPrimitiveValue z c).continuous.prodMk continuous_id

@[simp]
private theorem projection_comp_integralCocycleSectionOfBoundary
    [LocallyCompactSpace G]
    (z : Cohomology.trivialZModPCocyclesLifted p G 2)
    (c : (Cohomology.trivialZModPCochainsLifted p G).X 1)
    (hc : ((Cohomology.trivialZModPCochainsLifted p G).d 1 2).hom c =
      ((Cohomology.trivialZModPCochainsLifted p G).iCycles 2).hom z) :
    (H2CocycleExtension.projection z).comp
        (integralCocycleSectionOfBoundary z c hc) =
      ContinuousMonoidHom.id G :=
  rfl

/-- A degree-two cocycle with zero homology class has a continuous splitting. -/
private theorem exists_integralCocycleSection_of_class_eq_zero
    [LocallyCompactSpace G]
    (z : Cohomology.trivialZModPCocyclesLifted p G 2)
    (hz : ContinuousCohomology.π
      (Cohomology.trivialZModPLifted p G) 2 z = 0) :
    ∃ s : G →ₜ* H2CocycleExtension z,
      (H2CocycleExtension.projection z).comp s =
        ContinuousMonoidHom.id G := by
  obtain ⟨c, hc⟩ := Cohomology.exists_boundary_of_homologyπ_apply_eq_zero
    (Cohomology.trivialZModPLifted p G) 1 z hz
  exact ⟨integralCocycleSectionOfBoundary z c hc,
    projection_comp_integralCocycleSectionOfBoundary z c hc⟩

/-- Conversely, a continuous section of a cocycle extension makes the
represented degree-two class vanish. -/
private theorem integralCocycleClass_eq_zero_of_section
    [LocallyCompactSpace G]
    (z : Cohomology.trivialZModPCocyclesLifted p G 2)
    (s : G →ₜ* H2CocycleExtension z)
    (hs : (H2CocycleExtension.projection z).comp s =
      ContinuousMonoidHom.id G) :
    ContinuousCohomology.π
      (Cohomology.trivialZModPLifted p G) 2 z = 0 := by
  let b : C(G, FreeProPH2Cocycle.A p) :=
    { toFun := fun g => (s g).left
      continuous_toFun :=
        (continuous_fst.comp
          (H2CocycleExtension.toProdHomeomorph z).continuous).comp
            s.continuous_toFun }
  have hsright (g : G) : (s g).right = g := by
    have h := congrArg (fun f : G →ₜ* G => f g) hs
    exact h
  have hb : ∀ g h, b (g * h) =
      b g + b h + normalizedCocycle z g h := by
    intro g h
    have hmul := congrArg H2CocycleExtension.left (s.map_mul g h)
    change (s (g * h)).left =
      (s g).left + (s h).left +
        normalizedCocycle z (s g).right (s h).right at hmul
    change (s (g * h)).left =
      (s g).left + (s h).left + normalizedCocycle z g h
    simpa only [hsright] using hmul
  let K := Cohomology.trivialZModPCochainsLifted p G
  let c : K.X 1 := homogeneousPrimitive z b
  have hc : (K.d 1 2).hom c = (K.iCycles 2).hom z :=
    homogeneousPrimitive_boundary z b hb
  have hzc : (K.toCycles 1 2).hom c = z := by
    apply Cohomology.topModule_mono_injective_lifted (K.iCycles 2)
    calc
      (K.iCycles 2).hom ((K.toCycles 1 2).hom c) = (K.d 1 2).hom c := by
        exact ConcreteCategory.congr_hom (K.toCycles_i 1 2) c
      _ = (K.iCycles 2).hom z := hc
  rw [← hzc]
  exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ 1 2) c

/-- A degree-two cocycle extension splits continuously exactly when its
represented class vanishes. -/
theorem exists_integralCocycleSection_iff_class_eq_zero
    [LocallyCompactSpace G]
    (z : Cohomology.trivialZModPCocyclesLifted p G 2) :
    (∃ s : G →ₜ* H2CocycleExtension z,
      (H2CocycleExtension.projection z).comp s =
        ContinuousMonoidHom.id G) ↔
      ContinuousCohomology.π
        (Cohomology.trivialZModPLifted p G) 2 z = 0 := by
  constructor
  · rintro ⟨s, hs⟩
    exact integralCocycleClass_eq_zero_of_section z s hs
  · exact exists_integralCocycleSection_of_class_eq_zero z


end
end JannsenWingberg
