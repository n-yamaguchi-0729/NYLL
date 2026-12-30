/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Monodromy.Specialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGalois

/-!
# Restriction of monodromy to a field-valued point

In a square of schemes over a field-valued point, use the same path on
the field as the arithmetic exact sequence. Then the resulting square on
fundamental groups commutes strictly. Thus a homotopy exact sequence with
injective geometric map gives the specialization formula on outer actions.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Monodromy

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.ContinuousAut

universe u

variable (k L : Type u) [Field k] [Field L] [Algebra k L] [IsSepClosure k L]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The comparison at an arbitrary geometric point, using the path of the
NYLL arithmetic homomorphism. -/
def galoisAt (z : Spec (.of Ω) ⟶ Spec (.of k)) : (L ≃ₐ[k] L) ≃ₜ* Aut (fiber z) := by
  let : IsSepClosed L := IsSepClosure.sep_closed k
  let t : fiber z ≅ fib k L := (nonempty_fiber_iso z (ξ k L)).some
  exact (suppliedGaloisEquivFundamentalGroup k L).trans (continuousConjAut t).symm

theorem galoisAt_arithmetic {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (z : Spec (.of Ω) ⟶ X) (g : Aut (fiber z)) :
    galoisAt k L (z ≫ f) (arithmeticFundamentalGroupHom k L f z g) =
      fundamentalGroupHom f z g := by
  exact (galoisAt k L (z ≫ f)).apply_symm_apply (fundamentalGroupHom f z g)

variable {B C X : Scheme.{u}}

/-- The map of the field-valued point with a specified target base point. -/
def pointHom (x : Spec (.of k) ⟶ B) (z : Spec (.of Ω) ⟶ Spec (.of k))
    (b : Spec (.of Ω) ⟶ B) (hz : z ≫ x = b) : (L ≃ₐ[k] L) →ₜ* Aut (fiber b) :=
  (pointedFundamentalGroupHom x z b hz).comp
    (ContinuousMonoidHom.ofClass (galoisAt k L z))

variable (f : X ⟶ Spec (.of k)) (j : X ⟶ C) (p : C ⟶ B) (x : Spec (.of k) ⟶ B)

/-- The comparison takes place at the image of the chosen arithmetic point. -/
theorem pointHom_square (h : j ≫ p = f ≫ x)
    (z : Spec (.of Ω) ⟶ X) (g : Aut (fiber z)) :
    fundamentalGroupHom p (z ≫ j) (fundamentalGroupHom j z g) =
      pointHom k L x (z ≫ f) ((z ≫ j) ≫ p) (by rw [Category.assoc, Category.assoc, h])
        (arithmeticFundamentalGroupHom k L f z g) := by
  let b := (z ≫ j) ≫ p
  have hz : (z ≫ f) ≫ x = b := by
    change _ = (z ≫ j) ≫ p
    rw [Category.assoc, Category.assoc, h]
  have he : (pointedFundamentalGroupHom p (z ≫ j) b rfl).comp
      (pointedFundamentalGroupHom j z (z ≫ j) rfl) =
      (pointedFundamentalGroupHom x (z ≫ f) b hz).comp
        (pointedFundamentalGroupHom f z (z ≫ f) rfl) := by
    rw [pointedFundamentalGroupHom_comp, pointedFundamentalGroupHom_comp]
    exact congrArg (fun a : {a : X ⟶ B // z ≫ a = b} =>
      pointedFundamentalGroupHom a.val z b a.property)
      (show (⟨j ≫ p, (Category.assoc z j p).symm⟩ : {a : X ⟶ B // z ≫ a = b}) =
        ⟨f ≫ x, by rw [← h, ← Category.assoc]⟩ from Subtype.ext h)
  change _ = pointedFundamentalGroupHom x (z ≫ f) b hz
    (galoisAt k L (z ≫ f) (arithmeticFundamentalGroupHom k L f z g))
  rw [galoisAt_arithmetic]
  exact DFunLike.congr_fun he g

variable [CompactSpace X] [QuasiSeparatedSpace X]
  [ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
  (xi : Spec (.of Ω) ⟶ Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)

local notation "z₀" => xi ≫ Limits.pullback.snd _ f

/-- For a square over a field-valued point, exactness with the indicated
geometric fiber identifies the specialization of the outer monodromy of
the family with the geometric outer Galois action of the fiber. -/
theorem schemePoint_specialization (h : j ≫ p = f ≫ x)
    (hp : Function.Surjective (fundamentalGroupHom p (z₀ ≫ j)))
    (hi : Function.Injective ((fundamentalGroupHom j z₀).comp
      (fundamentalGroupHom (Limits.pullback.snd _ f) xi)))
    (hex : (fundamentalGroupHom p (z₀ ≫ j)).toMonoidHom.ker =
      ((fundamentalGroupHom j z₀).comp
        (fundamentalGroupHom (Limits.pullback.snd _ f) xi)).toMonoidHom.range) :
    let ρ := fundamentalGroupHom p (z₀ ≫ j)
    let _ : CompactSpace ρ.toMonoidHom.ker :=
      (ContinuousMonoidHom.isClosed_ker ρ).isClosedEmbedding_subtypeVal.compactSpace
    let r := pointHom k L x (z₀ ≫ f) ((z₀ ≫ j) ≫ p)
      (by rw [Category.assoc z₀, Category.assoc z₀, h])
    ∃ e : Aut (fiber xi) ≃ₜ* ρ.toMonoidHom.ker,
      (∀ y, (e y).val = fundamentalGroupHom j z₀
        (fundamentalGroupHom (Limits.pullback.snd _ f) xi y)) ∧
      ∀ γ, outerCongr e (geometricOuterAction k L X f xi γ) =
        quotientOuterAction ρ hp (r γ) :=
  geometricOuterAction_specialization k L X f xi _ hp _ _
    (pointHom_square k L f j p x h z₀) hi hex

end Nyll.ModuliOfCurves.Monodromy
