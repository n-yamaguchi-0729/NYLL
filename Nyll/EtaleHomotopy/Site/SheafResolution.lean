/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.ChainRepresentability
public import Nyll.EtaleHomotopy.Site.LevelCohomology
public import Nyll.EtaleHomotopy.Site.RestrictionAdjunctions

/-!
# An exact resolution of constant sheaves

Sheafification of the augmented simplex chains is exact. Each term
is naturally isomorphic to extension of the constant sheaf from a
single level. This is the resolution in the proof of Friedlander,
Proposition 2.4.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

open CategoryTheory.Limits Opposite
open scoped Simplicial

namespace SimplexResolution

open EtaleOpen

noncomputable section

variable (X : SimplicialObject Scheme.{u}) (R : Ab.{u + 1}) (n : ℕ)

/-- Exact augmented resolution in sheaves on the simplicial étale site. -/
def sheafTower : ExactTower (AbelianSheaf X) :=
  (presheafTower X R).map (presheafToSheaf (etaleTopology X) Ab.{u + 1})

/-- Augmentation target of the simplex resolution. -/
theorem sheafTower_zero :
    (sheafTower X R).obj 0 = (constantSheaf (etaleTopology X) Ab.{u + 1}).obj R := rfl

/-- The sheafified term corepresents maps out of `R` into the sections
over the whole scheme in degree `n`. -/
def sheafHomEquiv (F : AbelianSheaf X) :
    ((sheafTower X R).obj (n + 1) ⟶ F) ≃ (R ⟶ (wholeSections X Ab.{u + 1} n).obj F) :=
  ((sheafificationAdjunction (etaleTopology X) Ab.{u + 1}).homEquiv (term X R n) F).trans
    (homEquiv X R n F.obj)

theorem sheafHomEquiv_naturality {F G : AbelianSheaf X}
    (f : (sheafTower X R).obj (n + 1) ⟶ F) (g : F ⟶ G) :
    sheafHomEquiv X R n G (f ≫ g) =
      sheafHomEquiv X R n F f ≫ (wholeSections X Ab.{u + 1} n).map g := by
  unfold sheafHomEquiv
  erw [Equiv.trans_apply, Equiv.trans_apply]
  erw [Adjunction.homEquiv_naturality_right]
  exact (Category.assoc (ι R ((whole X).obj (op ⦋n⦌)) (𝟙 _))
    (((sheafificationAdjunction (etaleTopology X) Ab.{u + 1}).homEquiv
      (term X R n) F f).app _) (g.hom.app _)).symm

/-- Extension of a constant sheaf from the specified degree. -/
abbrev extension :=
  (leftExtension X (op ⦋n⦌) Ab.{u + 1}).obj
    ((constantSheaf (X _⦋n⦌).smallEtaleTopology Ab.{u + 1}).obj R)

/-- The composition of two adjunctions identifying the extended sheaf. -/
def extAdjunction :
    constantSheaf (X _⦋n⦌).smallEtaleTopology Ab.{u + 1} ⋙
      leftExtension X (op ⦋n⦌) Ab.{u + 1} ⊣ wholeSections X Ab.{u + 1} n :=
  (constantSheafAdj _ _ (isTerminalIdentity (X _⦋n⦌))).comp
    (restrictionLeftAdjunction X (op ⦋n⦌) Ab.{u + 1})

/-- The sheafified chain term is the extension of the constant sheaf
from that degree. -/
def termIsoExtension : (sheafTower X R).obj (n + 1) ≅ extension X R n := by
  let e : coyoneda.obj (op ((sheafTower X R).obj (n + 1))) ≅
      coyoneda.obj (op (extension X R n)) :=
    NatIso.ofComponents (fun F ↦ ((sheafHomEquiv X R n F).trans
      ((extAdjunction X n).homEquiv R F).symm).toIso) (by
        intro F G g
        apply ConcreteCategory.hom_ext
        intro f
        change ((extAdjunction X n).homEquiv R G).symm (sheafHomEquiv X R n G (f ≫ g)) =
          ((extAdjunction X n).homEquiv R F).symm (sheafHomEquiv X R n F f) ≫ g
        rw [sheafHomEquiv_naturality, Adjunction.homEquiv_naturality_right_symm])
  exact (Coyoneda.fullyFaithful.preimageIso e).unop.symm

end

end SimplexResolution

end EtaleHomotopy
