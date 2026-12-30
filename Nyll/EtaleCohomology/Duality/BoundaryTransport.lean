/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Duality.BoundaryForm
public import Nyll.EtaleCohomology.Duality.ClosedTransport
public import Nyll.EtaleCohomology.Duality.OpenTransport
import Nyll.EtaleCohomology.Duality.SupportedSource

/-!
# Equivariance of the boundary obstruction

Apply exact inverse image on all three spaces. On the closed part use
the right mate of the comparison, and on the open part restrict the
induced map on the kernels. This proves equivariance without choosing
a trace or a splitting of the localization sequence.
-/

public section

universe a b c

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Stacks.ExtAdjunction
open EtaleCohomology.Classical

namespace EtaleCohomology.Duality

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E] [HasExt.{a} C] [HasExt.{b} D] [HasExt.{c} E]
    [EnoughInjectives C] [EnoughInjectives E]
    {L : D ⥤ C} {R : C ⥤ D} {I : C ⥤ E} {J : E ⥤ C}
    (j : L ⊣ R) (i : I ⊣ J)
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    [I.Additive] [PreservesFiniteLimits I] [PreservesFiniteColimits I]
    [J.Additive] [PreservesFiniteLimits J] [PreservesFiniteColimits J]
    {O : C} {w : j.counit.app O ≫ i.unit.app O = 0}
    (hs : (ShortComplex.mk (j.counit.app O) (i.unit.app O) w).ShortExact)
    {m s N : ℕ} (hm : s + 1 + m = N)
    {F : C ⥤ C} {G : D ⥤ D} {H : E ⥤ E}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- Naturality of the full obstruction pairing under compatible inverse images. -/
theorem transportsExt_boundaryForm (τ : R ⋙ G ≅ F ⋙ R) (σ : I ⋙ H ≅ F ⋙ I)
    (u : F.obj O ⟶ O)
    {w' : j.counit.app (F.obj (L.obj (R.obj O))) ≫ i.unit.app (F.obj (L.obj (R.obj O))) = 0}
    (hs' : (ShortComplex.mk _ _ w').ShortExact)
    {x x' : Ext.{b} (R.obj O) (R.obj O) m} {z z' : Ext.{c} (I.obj O) (I.obj O) s}
    (hx : TransportsExt G (τ.hom.app O ≫ R.map u) (τ.hom.app O ≫ R.map u) x x')
    (hz : TransportsExt H (σ.hom.app O ≫ I.map u) (σ.hom.app O ≫ I.map u) z z') :
    TransportsExt F u u (boundaryForm j i hs hm x z) (boundaryForm j i hs hm x' z') := by
  let S := ShortComplex.mk (j.counit.app O) (i.unit.app O) w
  have : Mono (j.counit.app O) := hs.mono_f
  have : IsIso (j.counit.app (F.obj (L.obj (R.obj O)))) :=
    isIso_of_transformed_support i σ (j.counit.app O) w hs'
  let v := closedTransport i σ (σ.hom.app O ≫ I.map u)
  have hv : F.map (i.unit.app O) ≫ v = u ≫ i.unit.app O := closedTransport_unit i σ u
  obtain ⟨l, hl⟩ := exists_transport_kernel (F := F) hs u v hv
  let φ : S.map F ⟶ S := {
    τ₁ := l
    τ₂ := u
    τ₃ := v
    comm₁₂ := hl.symm
    comm₂₃ := hv.symm }
  obtain ⟨b, rfl⟩ := (extMap_bijective i O (I.obj O) s).surjective z
  obtain ⟨b', rfl⟩ := (extMap_bijective i O (I.obj O) s).surjective z'
  have hb := transportsExt_of_closed i σ u _ b b' hz
  have he := TransportsExt.extClass hs φ
  have hy := transportsExt_of_open j τ u l hl x x' hx
  rw [boundaryForm_extMap, boundaryForm_extMap]
  exact (hb.comp he rfl).comp hy hm

end EtaleCohomology.Duality
