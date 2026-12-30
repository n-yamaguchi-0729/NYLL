/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Infinitesimal.BaseIdentification
public import Nyll.ModuliOfCurves.Infinitesimal.Zeros
public import StacksFrontier.AlgebraicGeometry.Quot.CurveFamilyOverField

/-!
# Nontrivial infinitesimal stabilizers on the big site

Pass from an endomorphism of an abstract pullback of the sheaf of a curve
to an endomorphism of its scheme model. Both pullback squares are
preserved by the forgetful functor from the big site.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Infinitesimal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Curves

universe u

variable {B : BigFppfSite.{u}} {hZ : B.Contains integerBase}
  {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
  [LocallyOfFiniteType p] (hX : B.Contains X) (hk : B.Contains (Spec (.of k)))
  (hD : B.Contains (Spec (dual (.of k)))) {n : ℕ}

theorem exists_zeros_on_scheme {Z : BigFppfOver B integerBase hZ}
    {π : Z ⟶ integerSiteObject B hZ hX} {b : Z ⟶ integerSiteObject B hZ hD}
    (sq : IsPullback π b (integerSiteMap B hZ hX hk p)
      (integerSiteMap B hZ hD hk (dualNumberToBase k)))
    (s : Fin n → (integerSiteObject B hZ hk ⟶ integerSiteObject B hZ hX))
    (hs : ∀ i, s i ≫ integerSiteMap B hZ hX hk p = 𝟙 _) (hi : Function.Injective s)
    (g : Z ⟶ Z) (hne : g ≠ 𝟙 _) (hg : g ≫ b = b)
    (hred : ∀ (L : BigFppfOver B integerBase hZ) (a : L ⟶ Z)
      (y : L ⟶ integerSiteObject B hZ hk),
      a ≫ b = y ≫ integerSiteMap B hZ hk hD (zeroSection (.of k)) → a ≫ g = a)
    (hfix : ∀ i, ∃ τ : integerSiteObject B hZ hD ⟶ Z, τ ≫ b = 𝟙 _ ∧
      τ ≫ π = integerSiteMap B hZ hD hk (dualNumberToBase k) ≫ s i ∧ τ ≫ g = τ) :
    ∃ D : SheafDerivationOf p, D ≠ 0 ∧ ∃ t : Fin n → X, Function.Injective t ∧
      ∀ i, ∃ hx : IsClosed ({t i} : Set X), D.Fixes (t i) hx := by
  let G := BigFppfOver.toScheme B integerBase hZ
  have : PreservesLimitsOfShape WalkingCospan G := by apply comp_preservesLimitsOfShape
  let z := integerSiteMap B hZ hk hD (zeroSection (.of k))
  have hj := hred _ _ _ (pullback.condition (f := b) (g := z))
  have hc : IsPullback (G.map (pullback.fst b z)) (G.map (pullback.snd b z))
      (G.map b) (zeroSection (.of k)) := (IsPullback.of_hasPullback b z).map G
  have hb : G.map g ≫ G.map b = G.map b := by rw [← G.map_comp, hg]
  let σ := Vertical.ofPullback hc (G.map g) hb (by rw [← G.map_comp, hj])
  have hsq : IsPullback (G.map π) (G.map b) p (dualNumberToBase k) := sq.map G
  refine σ.exists_derivation_with_zeros hsq ?_ (fun i => G.map (s i)) ?_ ?_ ?_
  · intro h
    exact hne (G.map_injective (h.trans (G.map_id Z).symm))
  · intro i
    exact (G.map_comp _ _).symm.trans ((congrArg G.map (hs i)).trans (G.map_id _))
  · exact fun _ _ e => hi (G.map_injective e)
  · intro i
    obtain ⟨τ, ht, hp, he⟩ := hfix i
    refine ⟨G.map τ, ?_, ?_, ?_⟩
    · exact (G.map_comp τ b).symm.trans ((congrArg G.map ht).trans (G.map_id _))
    · exact (G.map_comp τ π).symm.trans ((congrArg G.map hp).trans (G.map_comp _ _))
    · change G.map τ ≫ G.map g = G.map τ
      rw [← G.map_comp, he]

end Nyll.ModuliOfCurves.Infinitesimal
