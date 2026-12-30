/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Frobenius.ConstantLevels
public import Nyll.EtaleCohomology.Frobenius.LevelIsomorphisms
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.ConstantSystem
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationSheaf
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseTrivialConstant
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ConstantLevelExtComparison

/-!
# Identifying the rank-one trivial sheaf with the constant adic system

At a finite level the two sheaves come from the same finite cyclic
module. Fullness of the finite monodromy equivalence gives the finiteness
needed to choose compatible isomorphisms.
-/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory Matrix
open Stacks.EtaleCohomology

namespace EtaleCohomology

attribute [local instance] ModuleCat.hasLimitsOfSize

private theorem finite_iso_of_full {C D : Type*} [Category* C] [Category* D]
    (T : C ⥤ D) [T.Full] {M : C} [Finite (M ⟶ M)] {X Y : D}
    (e : T.obj M ≅ X) (d : T.obj M ≅ Y) : Finite (X ≅ Y) := by
  have : Finite (T.obj M ⟶ T.obj M) :=
    Finite.of_surjective (fun f : M ⟶ M => T.map f)
      (fun f => ⟨T.preimage f, T.map_preimage f⟩)
  exact Finite.of_injective (fun f : X ≅ Y => e.hom ≫ f.hom ≫ d.inv)
    fun _ _ h => Iso.ext ((cancel_mono d.inv).mp ((cancel_epi e.hom).mp h))

private theorem finite_end_trivial {G : Type (u + 1)} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (m : ℕ) [NeZero m] :
    Finite (trivialContinuousModule (G := G) m ⟶ trivialContinuousModule (G := G) m) := by
  let M := trivialContinuousModule (G := G) m
  let v : (M ⟶ M) → ULift.{u + 1} (ZMod m) → ULift.{u + 1} (ZMod m) :=
    fun f => f.hom.hom.hom.hom.hom
  exact Finite.of_injective v fun _ _ h =>
    finiteTypeContinuousModule_hom_ext m (fun x => congrFun h x)

variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ)
    [∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
      ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
        (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
        (SmallEtale.topology B S.obj S.property)
        (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
    [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
      HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
        (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
    [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.obj X.property)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
    [Fact ℓ.Prime] [IsNoetherian X.obj] [ConnectedSpace X.obj]
    (x : GeometricPoint X.obj)

private theorem trivial_level_comparison
    (h : Continuous (1 : EtaleFundamentalGroup X.obj x →* GL (Fin 1) ℚ_[ℓ])) (n : ℕ) :
    let F := LAdicSheaf.representationSheaf B X x 1 h
    let G := LAdicSheaf.constantSystem B X ℓ
    Finite (F.level n ≅ G.level n) ∧ Nonempty (F.level n ≅ G.level n) := by
  have := compactSpace_etaleFundamentalGroup X.obj x
  have : NeZero (ℓ ^ (n + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  let N := ℓ ^ (n + 1)
  let T := lisseSheaf B X x (ZMod N)
  let M := trivialContinuousModule (G := EtaleFundamentalGroup X.obj x) N
  let F := LAdicSheaf.representationSheaf B X x 1 h
  let G := LAdicSheaf.constantSystem B X ℓ
  have : Finite (M ⟶ M) := finite_end_trivial _
  obtain ⟨v⟩ := nonempty_levelModule_trivial_iso h (n + 1)
  let e : T.obj M ≅ F.level n := T.mapIso v.symm
  obtain ⟨u⟩ := nonempty_lisseEtaleSheaf_trivialContinuousModule_iso B X x N
  let E := (SmallEtale.sheafEquiv B X.obj X.property (ModuleCat.{u + 1} (ZMod N))).functor
  let d : T.obj M ≅ G.level n :=
    E.preimageIso (u ≪≫ (LAdicSheaf.etaleLevelConstantSystemIso B X ℓ n).symm)
  exact ⟨finite_iso_of_full T e d, ⟨e.symm ≪≫ d⟩⟩

/-- The actual representation-sheaf functor of Weil II sends the trivial
one-dimensional representation to the constant adic system, up to isomorphism. -/
theorem nonempty_trivial_representationSheaf_iso
    (h : Continuous (1 : EtaleFundamentalGroup X.obj x →* GL (Fin 1) ℚ_[ℓ])) :
    Nonempty (LAdicSheaf.representationSheaf B X x 1 h ≅ LAdicSheaf.constantSystem B X ℓ) :=
  nonempty_adic_iso_of_finite_levels B X ℓ _ _
    (fun n => (trivial_level_comparison B X ℓ x h n).1)
    (fun n => (trivial_level_comparison B X ℓ x h n).2)

end EtaleCohomology
