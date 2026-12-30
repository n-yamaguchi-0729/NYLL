/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Rectangle
public import Nyll.EtaleHomotopy.Whitehead.SingularMap

/-!
# A based homotopy inverse on realizations

A map of realizations preserving their marks which is an unbased
homotopy equivalence has a left homotopy inverse through based maps.
Apply homotopy extension to the inclusions of the two distinguished
vertices. The resulting left inverse is again a homotopy equivalence,
so a second application gives a two-sided inverse on homotopy classes.
-/

@[expose] public section

noncomputable section

open CategoryTheory ContinuousMap
open scoped SSet Simplicial unitInterval

universe u

namespace EtaleHomotopy.CW

variable {X Y : PointedSSet.{u}}

/-- A distinguished vertex is a simplicial monomorphism. -/
theorem mono_mark (X : PointedSSet.{u}) : Mono X.hom :=
  ⟨fun _ _ _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- An unbased left homotopy inverse to an equivalence is itself an equivalence. -/
theorem EquivMap.of_left_inverse {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : C(A, B)} {g : C(B, A)} (h : EquivMap f)
    (e : (ContinuousMap.id A).Homotopic (g.comp f)) : EquivMap g := by
  obtain ⟨d, rfl⟩ := h
  have h' : EquivMap d.invFun := ⟨d.symm, rfl⟩
  exact h'.homotopic ((e.comp (Homotopic.refl d.invFun)).trans
    ((Homotopic.refl g).comp d.right_inv))

/-- Lift the constant path on the mark, starting at the identity. -/
theorem basedInverse (f : |X.right| ⟶ |Y.right|) (hf : EquivMap f.hom)
    (h : SSet.toTop.map X.hom ≫ f = SSet.toTop.map Y.hom) :
    ∃ g : |Y.right| ⟶ |X.right|, EquivMap g.hom ∧
      SSet.toTop.map Y.hom ≫ g = SSet.toTop.map X.hom ∧
      ∃ H : TopCat.Homotopy (𝟙 _) (f ≫ g),
        ∀ (t : I) a, H (t, SSet.toTop.map X.hom a) = SSet.toTop.map X.hom a := by
  have := mono_mark X
  have := mono_mark Y
  let v := (SSet.toTop.map X.hom).hom
  have w (a : C(|Y.right|, |X.right|)) :
      (a.comp f.hom).comp v = a.comp (SSet.toTop.map Y.hom).hom := by
    exact congrArg (fun b : |(Δ[0] : SSet.{u})| ⟶ |Y.right| ↦ a.comp b.hom) h
  obtain ⟨g, hg, p, hp⟩ := rectangle (restriction X.hom |X.right|)
    (restriction Y.hom |X.right|) (hf.precomp |X.right|) EquivMap.id
    w (ContinuousMap.id _) v (Path.refl v)
  let H : TopCat.Homotopy (𝟙 _) (f ≫ TopCat.ofHom g) := homotopy (Z := |X.right|) p
  refine ⟨TopCat.ofHom g, hf.of_left_inverse ⟨H⟩, ?_, H, fun t a ↦ ?_⟩
  · exact ConcreteCategory.hom_ext _ _ fun a ↦ DFunLike.congr_fun hg a
  · exact DFunLike.congr_fun (hp t) a

end EtaleHomotopy.CW
