/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Infinitesimal.Site
public import Nyll.ModuliOfCurves.Spaces.LabelMaps

/-!
# The infinitesimal stabilizer of a marked family

Work in the actual category of elements of the markings. No
representability hypothesis is needed on the total spaces over arbitrary
test objects. A scheme model of the single geometric fiber suffices.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Spaces.Family

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  Stacks.Curves Markings Infinitesimal

universe u v w

variable {B : BigFppfSite.{u}} {hZ : B.Contains integerBase}
  {D : Type w} [Category.{v} D] {r : D ⥤ BigFppfOver B integerBase hZ}
  (F : Family r) {n : ℕ} {k : Type u} [Field k] [IsAlgClosed k]
  {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
  (hX : B.Contains X) (hk : B.Contains (Spec (.of k)))
  (hD : B.Contains (Spec (dual (.of k))))

/-- Nontrivial action on the total presheaf gives a nonzero vector field
with at least as many zeros as there are markings. -/
theorem exists_zeros_of_marked_vertical
    {x E Y : El (F.markings (Fin n))}
    (hx : r.obj x.base = integerSiteObject B hZ hk)
    (α : F.total.obj x.base ≅ yoneda.obj (integerSiteObject B hZ hX))
    (hα : α.hom ≫ yoneda.map (integerSiteMap B hZ hX hk p) =
      F.proj.app x.base ≫ yoneda.map (eqToHom hx))
    (q : E ⟶ x) [r.IsHomLift (integerSiteMap B hZ hD hk (dualNumberToBase k)) q.base]
    (j : Y ⟶ E) [r.IsHomLift (integerSiteMap B hZ hk hD (zeroSection (.of k))) j.base]
    (f : E ⟶ E) (hf : r.map f.base = 𝟙 _) (hred : j ≫ f = j)
    (hne : F.total.map f.base ≠ 𝟙 _) :
    ∃ V : SheafDerivationOf p, V ≠ 0 ∧ ∃ t : Fin n → X, Function.Injective t ∧
      ∀ i, ∃ h : IsClosed ({t i} : Set X), V.Fixes (t i) h := by
  let d := integerSiteMap B hZ hD hk (dualNumberToBase k)
  let z := integerSiteMap B hZ hk hD (zeroSection (.of k))
  let a := integerSiteMap B hZ hX hk p
  have he := IsHomLift.domain_eq r d q.base
  have hy := IsHomLift.domain_eq r z j.base
  have hx' : Nonempty (r.obj x.base).left.obj := by
    rw [hx]
    exact ⟨IsLocalRing.closedPoint k⟩
  have hf' : F.total.map f.base ≫ F.proj.app E.base = F.proj.app E.base := by
    rw [(F.cartesian f.base).w, hf, yoneda.map_id]
    exact Category.comp_id _
  have hred' : F.total.map j.base ≫ F.total.map f.base = F.total.map j.base := by
    rw [← F.total.map_comp]
    exact congrArg F.total.map (congrArg (Markings.forget (F.markings (Fin n))).map hred)
  obtain ⟨s, hs, hi, g, hg, hb, hj, ht⟩ :=
    exists_marked_endomorphism (IsPullback.of_hasPullback a d) hx he hy α hα
      (F.cartesian q.base) (IsHomLift.commSq r d q.base).w
      (F.cartesian j.base) (IsHomLift.commSq r z j.base).w
      (F.total.map f.base) hf' hred' hne
      (F.labelMap x) (F.labelMap_proj x) (F.labelMap_injective x hx')
      (F.labelMap E) (F.labelMap_proj E) (F.labelMap_natural q) (F.labelMap_fixed f hf)
  exact exists_zeros_on_scheme p hX hk hD (IsPullback.of_hasPullback a d) s hs hi g hg hb hj ht

end Nyll.ModuliOfCurves.Spaces.Family
