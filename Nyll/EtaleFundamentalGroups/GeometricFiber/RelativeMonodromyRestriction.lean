/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.RelativeMonodromyComposition
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverInjectivity

/-!
# Restricting original total monodromy to an actual connected cover

The original pointed finite-etale map is injective, and both pointed images are actual fibre
stabilizers. Trivial total monodromy therefore restricts to trivial relative monodromy on
the literal composed cover.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- Total monodromy restricts to the actual preimage subgroup on the
original relative cover, without a new kernel-comparison hypothesis. -/
theorem trivialMonodromy_relative_of_total
    {S : Scheme.{u}} [ConnectedSpace S]
    (B : FiniteEtale S) [ConnectedSpace B.left]
    (A : FiniteEtale B.left) [ConnectedSpace A.left]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ A.left) (y : Spec (.of Ω) ⟶ B.left)
    (z : Spec (.of Ω) ⟶ S) (hxy : x ≫ A.hom = y) (hyz : y ≫ B.hom = z)
    (N : Subgroup π₁ᵉᵗ(z)) [N.Normal] :
    let _ : IsFiniteEtale A.hom := A.prop
    let _ : IsFiniteEtale B.hom := B.prop
    trivialMonodromy (fiber z) N (FiniteEtale.mk (A.hom ≫ B.hom)) →
      trivialMonodromy (fiber y)
        (N.comap (pointedFundamentalGroupHom B.hom y z hyz).toMonoidHom) A := by
  intro instA instB htotal
  have : IsConnected A := isConnected_of_connectedSpace_left A
  let p := pointedFundamentalGroupHom B.hom y z hyz
  let q := pointedFundamentalGroupHom A.hom x y hxy
  let T : FiniteEtale S := FiniteEtale.mk (A.hom ≫ B.hom)
  have hxz : x ≫ T.hom = z := by
    change x ≫ (A.hom ≫ B.hom) = z
    rw [← Category.assoc, hxy, hyz]
  let xt := (fiberObjEquivHom z T).symm (Over.homMk x hxz)
  let xa := (fiberObjEquivHom y A).symm (Over.homMk x hxy)
  apply trivialMonodromy_of_normal_le_stabilizer (fiber y)
    (N.comap p.toMonoidHom) A xa
  intro b hb
  have hbp : p b ∈ (pointedFundamentalGroupHom T.hom x z hxz).toMonoidHom.range := by
    rw [pointedFundamentalGroupHom_range_eq_stabilizer T x z hxz]
    exact (trivialMonodromy_iff (fiber z) N T).mp htotal (p b) hb xt
  obtain ⟨a, ha⟩ := hbp
  have hcomp := DFunLike.congr_fun
    (pointedFundamentalGroupHom_comp A.hom B.hom x y z hxy hyz) a
  change p (q a) = pointedFundamentalGroupHom T.hom x z hxz a at hcomp
  have hab : q a = b := (pointedFundamentalGroupHom_injective B y z hyz)
    (hcomp.trans ha)
  rw [← pointedFundamentalGroupHom_range_eq_stabilizer A x y hxy]
  exact ⟨a, hab⟩

end AlgebraicGeometry.FiniteEtale
