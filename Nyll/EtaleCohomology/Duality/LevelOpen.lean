/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Duality.OpenLisse
public import Nyll.EtaleCohomology.Duality.PrimeTrace
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.CurveLisseLevelDuality

/-!
# Duality for the extension by zero at every prime-power level

We use the change of rings argument for the class of sheaves which are
extensions by zero from the given open. The stability results about
torsion subobjects in `CurveLisseLevelDuality` hold for every étale map.
Only the prime-field duality and the two cohomological dimension bounds
depend on the dimension of the ambient variety.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor
open Stacks.EtaleCohomology.LevelChange

namespace EtaleCohomology.Duality

attribute [local instance] ModuleCat.hasLimitsOfSize

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [IsAlgClosed k]
    (hℓ : IsUnit (ℓ : k)) {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [IsProper p] (m : ℕ) [SmoothOfRelativeDimension (m + 1) p]
    (U : X.Opens) (hu : (U : Set X).Nonempty) (n : ℕ)

include hℓ p hu

/-- Prime-power duality on a nonempty open of a smooth integral proper
variety, with values in the ambient constant sheaf. -/
theorem isDualityPerfect_level_lisse_open
    (t : Ext.{u + 1} (unitSheaf (X := X) (ℓ ^ (n + 1))) (unitSheaf (ℓ ^ (n + 1)))
      (2 * (m + 1)) →+ ZMod (ℓ ^ (n + 1))) (ht : Function.Injective t)
    (G : EtaleModules.{u, 0} (ZMod (ℓ ^ (n + 1))) U)
    (hG : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod (ℓ ^ (n + 1)))
      U.toScheme.smallEtaleTopology G) :
    Ext.IsDualityPerfect (unitSheaf (X := X) (ℓ ^ (n + 1))) (unitSheaf (ℓ ^ (n + 1)))
      (2 * (m + 1)) t ((etaleModuleExtensionByZero.{u, 0} (ZMod (ℓ ^ (n + 1))) U.ι).obj G) := by
  have : NeZero (ℓ ^ (n + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  let L := ZMod (ℓ ^ (n + 1))
  let E := etaleModuleExtensionByZero.{u, 0} L U.ι
  let O := unitSheaf (X := X) (ℓ ^ (n + 1))
  let B := unitSheaf (X := X) ℓ
  let v := dvd_pow_self_of_neZero (p := ℓ) (m := n + 1)
  let c := (unitSheafCoextendIso X ℓ (n + 1)).symm
  let P : ObjectProperty (EtaleModules.{u, 0} L X) := fun F =>
    ∃ H : EtaleModules.{u, 0} L U,
      Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant L U.toScheme.smallEtaleTopology H ∧
        Nonempty (F ≅ E.obj H)
  have hP : ∀ F, P F → P (cokernel (torsionCounit X F)) := by
    rintro F ⟨H, hH, ⟨e⟩⟩
    exact ⟨_, isFiniteTypeLocallyConstant_cokernel_torsionCounit _ H hH,
      nonempty_cokernel_torsionCounit_extensionByZero_iso U.ι H e⟩
  have hD : PowExact ℓ (n + 1) O := powExact_constantSheaf_zmod ℓ (n + 1) X
  obtain ⟨s, hs, hst⟩ := exists_prime_trace n hℓ p (m + 1) t ht
  have h₁ : ∀ F, P F → Ext.IsDualityPerfect B ((coextend X v).obj O) (2 * (m + 1))
      (levelTrace X v t) ((coextend X v).obj F) := by
    rintro F ⟨H, hH, ⟨e⟩⟩
    obtain ⟨M, hM, ⟨d⟩⟩ := exists_isFiniteTypeLocallyConstant_coextend_iso U.ι hH e
    refine Ext.isDualityPerfect_of_iso d.symm ?_
    rw [Ext.isDualityPerfect_transport_iff (levelTrace X v t) (Iso.refl B) c,
      show Ext.transportTrace (levelTrace X v t) (Iso.refl B) c =
        (zmodPowEmbedding ℓ (n + 1)).comp s from hst.symm]
    apply (Ext.isDualityPerfect_comp_iff_of_injective s _
      (injective_zmodPowEmbedding ℓ (n + 1)) _ ?_).mpr
    · exact isDualityPerfect_lisse_open hℓ p m U hu s hs M hM
    · intro q φ
      exact exists_comp_zmodPowEmbedding_eq ℓ (n + 1)
        (fun x => nsmul_eq_zero_of_nsmul_id (nsmul_id_unitSheaf (X := X) (N := ℓ)) x) φ
  have hv : ∀ F, P F → ∀ q, 2 * (m + 1) < q →
      Subsingleton (Ext ((coextend X v).obj F) ((coextend X v).obj O) q) := by
    rintro F ⟨H, hH, ⟨e⟩⟩ q hq
    obtain ⟨M, hM, ⟨d⟩⟩ := exists_isFiniteTypeLocallyConstant_coextend_iso U.ι hH e
    have := subsingleton_lisse_open p m U M hM q hq
    exact subsingleton_ext_of_iso d c q
  have hd := (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field (m + 1) p).le
  exact isDualityPerfect_of_coextend X hD t P hP h₁
    (fun _ _ => subsingleton_ext_unitSheaf_of_proper p (m + 1) hd _ _ (by omega))
    (fun F hF => subsingleton_ext_of_coextend X hD P hP hv F hF _ (by omega))
    (E.obj G) ⟨G, hG, ⟨Iso.refl _⟩⟩

end EtaleCohomology.Duality
