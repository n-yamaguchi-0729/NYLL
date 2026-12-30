/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Transport.Product
public import Mathlib.Algebra.Category.Grp.Basic

/-!
# The higher homotopy local system

The fundamental groupoid acts by change of basepoint on the homotopy
groups. In dimensions two and above, use the associated abelian groups
as coefficients. A continuous family of cubes realizes this action.
-/

@[expose] public section

noncomputable section

open CategoryTheory FundamentalGroupoid
open scoped Topology Topology.Homotopy

universe u

namespace EtaleHomotopy.Higher

open Collar

variable (n : ℕ) [Nontrivial (Fin n)] (Z : Type u) [TopologicalSpace Z]

/-- The abelian group of homotopy classes of based cubes at a point. -/
abbrev localGroup (x : Z) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (Additive (HomotopyGroup (Fin n) Z x))

/-- Transport in the higher homotopy groups, written additively. -/
def localTransport {x y : Z} (r : Path x y) : localGroup n Z x ⟶ localGroup n Z y :=
  AddCommGrpCat.ofHom (MonoidHom.toAdditive (transportEquiv r (Fin n)).toMonoidHom)

/-- The local system of higher homotopy groups of a space. -/
def localSystem : FundamentalGroupoid Z ⥤ AddCommGrpCat.{u} where
  obj x := localGroup n Z x.as
  map {x y} r := Quotient.lift (fun s : Path x.as y.as ↦ localTransport n Z s)
    (fun _ _ h ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a ↦
      congrArg Additive.ofMul (transport_homotopic h (Additive.toMul a)))) r
  map_id x := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a ↦
    congrArg Additive.ofMul (transport_refl x.as (Additive.toMul a)))
  map_comp := by
    rintro _ _ _ ⟨r⟩ ⟨s⟩
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a ↦
      congrArg Additive.ofMul (transport_trans r s (Additive.toMul a)))

variable {x y : Z}

/-- Evaluation on a path is the explicit transport on cubical classes. -/
theorem localSystem_map (r : Path x y) (a : HomotopyGroup (Fin n) Z x) :
    (localSystem n Z).map (fromPath (Path.Homotopic.Quotient.mk r)) (Additive.ofMul a) =
      Additive.ofMul (transport r (Fin n) a) := rfl

/-- A common boundary path in a continuously varying family of cubes
computes the action of the local system on the two ends. -/
theorem localSystem_homotopy (r : Path x y)
    {p : Ω^ (Fin n) Z x} {q : Ω^ (Fin n) Z y} (H : p.val.Homotopy q.val)
    (e : ∀ t z, z ∈ Cube.boundary (Fin n) → H (t, z) = r t) :
    (localSystem n Z).map (fromPath (Path.Homotopic.Quotient.mk r))
      (Additive.ofMul (Quotient.mk'' p : HomotopyGroup (Fin n) Z x)) =
      Additive.ofMul (Quotient.mk'' q : HomotopyGroup (Fin n) Z y) :=
  congrArg Additive.ofMul (transport_homotopy r H e)

end EtaleHomotopy.Higher
