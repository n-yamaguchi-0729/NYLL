/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Transition
public import Nyll.ModuliOfCurves.Monodromy.SchemePoint

/-!
# Specialization on fiber groups of cartesian covers

Let y be a functor such as the forgetful functor from pointed curves. A
test above a field-valued point need only map to the chosen test of the
base. The cartesian transition identifies the two resulting basepoints.
We construct the comparison square on arithmetic groups. The final
specialization statement separates this square from the exactness and
injectivity still needed for a universal curve.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Cover

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale (fundamentalGroupHom arithmeticFundamentalGroupHom)
open ProCGroups ProCGroups.ContinuousAut

universe u v w v' w'

variable {D : Type w} [Category.{v} D] (r : D ⥤ Scheme.{u})
  {E : Type w'} [Category.{v'} E] (y : E ⥤ D) {t : E} {d : D} (p : y.obj t ⟶ d)
  {Ω : Type u} [Field Ω]

/-- Restrict along the functor and transport to the given base test. -/
def mapToTest (z : Spec (.of Ω) ⟶ r.obj (y.obj t)) :
    Aut (fiber (y ⋙ r) t z) →ₜ* Aut (fiber r d (z ≫ r.map p)) :=
  (ContinuousMonoidHom.ofClass (continuousConjAut (transition r p z))).comp
    (map r y t z)

variable (k L : Type u) [Field k] [Field L] [Algebra k L] [IsSepClosure k L]
  [IsSepClosed Ω] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (j : X ⟶ r.obj (y.obj t)) (x : Spec (.of k) ⟶ r.obj d)

/-- The map of a scheme into a given test of the total category. -/
def fromScheme (z : Spec (.of Ω) ⟶ X) :
    Aut (FiniteEtale.fiber z) →ₜ* Aut (fiber (y ⋙ r) t (z ≫ j)) :=
  (pointHom (y ⋙ r) t (z ≫ j)).comp (fundamentalGroupHom j z)

/-- The arithmetic point homomorphism with specified image basepoint. -/
def fromField (z : Spec (.of Ω) ⟶ Spec (.of k)) (b : Spec (.of Ω) ⟶ r.obj d)
    (hz : z ≫ x = b) : (L ≃ₐ[k] L) →ₜ* Aut (fiber r d b) :=
  (pointHom r d b).comp (Monodromy.pointHom k L x z b hz)

variable (h : j ≫ r.map p = f ≫ x)

include h in
/-- The square on automorphism groups commutes before taking any outer quotient. -/
theorem arithmetic_square (z : Spec (.of Ω) ⟶ X) (g : Aut (FiniteEtale.fiber z)) :
    mapToTest r y p (z ≫ j) (fromScheme r y j z g) =
      fromField r k L x (z ≫ f) ((z ≫ j) ≫ r.map p)
        (by rw [Category.assoc z, Category.assoc z, h])
        (arithmeticFundamentalGroupHom k L f z g) := by
  change continuousConjAut (transition r p (z ≫ j))
    (map r y t (z ≫ j) (pointHom (y ⋙ r) t (z ≫ j) (fundamentalGroupHom j z g))) = _
  rw [map_pointHom, transition_pointHom, Monodromy.pointHom_square k L f j _ x h]
  rfl

variable [CompactSpace X] [QuasiSeparatedSpace X]
  [ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
  (xi : Spec (.of Ω) ⟶ Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)

local notation "z₀" => xi ≫ Limits.pullback.snd _ f

include h in
/-- For an exact sequence with the specified geometric kernel, the outer action
restricts at the given field point to the NYLL outer Galois action. -/
theorem specialization
    (hp : Function.Surjective (mapToTest r y p (z₀ ≫ j)))
    (hi : Function.Injective ((fromScheme r y j z₀).comp
      (fundamentalGroupHom (Limits.pullback.snd _ f) xi)))
    (hex : (mapToTest r y p (z₀ ≫ j)).toMonoidHom.ker =
      ((fromScheme r y j z₀).comp (fundamentalGroupHom
        (Limits.pullback.snd _ f) xi)).toMonoidHom.range) :
    let ρ := mapToTest r y p (z₀ ≫ j)
    let _ : CompactSpace ρ.toMonoidHom.ker :=
      (ContinuousMonoidHom.isClosed_ker ρ).isClosedEmbedding_subtypeVal.compactSpace
    let a := fromField r k L x (z₀ ≫ f) ((z₀ ≫ j) ≫ r.map p)
      (by rw [Category.assoc z₀, Category.assoc z₀, h])
    ∃ e : Aut (FiniteEtale.fiber xi) ≃ₜ* ρ.toMonoidHom.ker,
      (∀ σ, (e σ).val = fromScheme r y j z₀
        (fundamentalGroupHom (Limits.pullback.snd _ f) xi σ)) ∧
      ∀ γ, outerCongr e (Monodromy.geometricOuterAction k L X f xi γ) =
        quotientOuterAction ρ hp (a γ) :=
  Monodromy.geometricOuterAction_specialization k L X f xi _ hp _ _
    (arithmetic_square r y p k L f j x h z₀) hi hex

end Nyll.ModuliOfCurves.Cover
